# smtp25.py
from __future__ import annotations
import pandas as pd
import dns.resolver
import smtplib
import ssl
import re
import time
import random
import asyncio
import mimetypes
from typing import List, Tuple, Optional, Set, Dict, Any
import socket
from email.message import EmailMessage

from functools import lru_cache
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from email.utils import formataddr
import socks
import unicodedata
from dataclasses import dataclass, field
import threading
import requests
import logging
import aiodns

# ====================== Конфигурация / константы ======================
LOG_FILE = "errors.log"
SMTP_TIMEOUT = 20
SMTP_HOST = "smtp.gmail.com"
SMTP_PORT = 587
MIN_SEND_DELAY = 2  # Изменено с 3 на 2 для соответствия целевой нагрузке (2-6 секунд)
MAX_SEND_DELAY = 6
THREADS = 250  # Увеличено для 15 пользователей: 15 × 7.5 писем/сек = 112.5 писем/сек, запас до 250 потоков
SMTP_PORTS = [25]
MIN_NICK_LENGTH_WITH_SEPARATOR = 7
MIN_NICK_LENGTH_NO_SEPARATOR = 9
DNS_NAMESERVERS = ["8.8.8.8", "1.1.1.1", "9.9.9.9"]
DNS_LIFETIME = 12   # seconds
DNS_RETRIES = 2
API_URL = "http://89.185.85.54:5001/api"
API_KEY = "BeHappy Token Gjk78JTrgAfF2424nR"

# PTR / HELO domain fallback
PTR_HOST = "warmjump.aeza.network"

STOPWORDS: Set[str] = {
    "seller", "christian", "alexander", "franziska", "scharping", "koschella", "viktorija", "krimskrams", "sebastian", "privater", "anbieter", "anastasiia", "christina", "nataliaaa", "christian", "privater anbieter", "verkauf", "privat", "privatverkauf",
    "sale", "catharina", "aleksandra", "christine", "shop", "store", "privater.anbieter", "katharina", "dominique", "elisabeth", "gmbh", "uni"
}

def resolve_smtp_server(email: str) -> tuple[str, int, str]:
    """
    Возвращает (host, port, mode) для SMTP по домену email.
    mode: 'starttls' или 'ssl'.
    Fallback: ('smtp.gmail.com', 587, 'starttls').

    КУДА ДОБАВИТЬ:
    1. Вставьте эту функцию (и можно оставить словарь внутри неё как здесь)
       сразу ПОД блоком констант (после SMTP_PORT / STOPWORDS и т.п.) либо
       перед initialize_smtp_ctx. Главное — до вызова initialize_smtp_ctx.
    2. Если хотите вынести SMTP_HOST_MAP наружу — можете поднять словарь
       выше и оставить в функции только lookup.
    """
    domain = ""
    try:
        domain = (email or "").split("@", 1)[1].lower()
    except Exception:
        domain = ""

    SMTP_HOST_MAP = {
        # GMX
        "gmx.de":      ("mail.gmx.net", 587, "starttls"),
        "gmx.net":     ("mail.gmx.net", 587, "starttls"),
        "gmx.at":      ("mail.gmx.net", 587, "starttls"),
        # WEB.DE
        "web.de":      ("smtp.web.de", 587, "starttls"),
        # Yahoo
        "yahoo.com":   ("smtp.mail.yahoo.com", 587, "starttls"),
        "yahoo.co.uk": ("smtp.mail.yahoo.com", 587, "starttls"),
        # Yandex
        "yandex.ru":   ("smtp.yandex.com", 465, "ssl"),
        "yandex.com":  ("smtp.yandex.com", 465, "ssl"),
        # Mail.ru group
        "mail.ru":     ("smtp.mail.ru", 465, "ssl"),
        "bk.ru":       ("smtp.mail.ru", 465, "ssl"),
        "inbox.ru":    ("smtp.mail.ru", 465, "ssl"),
        "list.ru":     ("smtp.mail.ru", 465, "ssl"),
        # Microsoft / Outlook
        "outlook.com": ("smtp.office365.com", 587, "starttls"),
        "hotmail.com": ("smtp.office365.com", 587, "starttls"),
        "live.com":    ("smtp.office365.com", 587, "starttls"),
        "office365.com": ("smtp.office365.com", 587, "starttls"),
        # iCloud / Apple
        "icloud.com":  ("smtp.mail.me.com", 587, "starttls"),
        "me.com":      ("smtp.mail.me.com", 587, "starttls"),
        # AOL
        "aol.com":     ("smtp.aol.com", 587, "starttls"),
        # Gmail (оставляем для совместимости)
        "gmail.com":   ("smtp.gmail.com", 587, "starttls"),
        "googlemail.com": ("smtp.gmail.com", 587, "starttls"),
    }

    return SMTP_HOST_MAP.get(domain, ("smtp.gmail.com", 587, "starttls"))
# =====================================================================


def log_error(error_msg: str):
    ts = time.strftime("%Y-%m-%d %H:%M:%S")
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write(f"[{ts}] {error_msg}\n")
    except Exception:
        logging.exception("Failed to write error log")


TRANSLIT_TABLE = {
    'а': 'a', 'б': 'b', 'в': 'v', 'г': 'g', 'д': 'd', 'е': 'e', 'ё': 'e',
    'ж': 'zh', 'з': 'z', 'и': 'i', 'й': 'y', 'к': 'k', 'л': 'l', 'м': 'm',
    'н': 'n', 'о': 'o', 'п': 'p', 'р': 'r', 'с': 's', 'т': 't', 'у': 'u',
    'ф': 'f', 'х': 'h', 'ц': 'ts', 'ч': 'ch', 'ш': 'sh', 'щ': 'sch',
    'ъ': '', 'ы': 'y', 'ь': '', 'э': 'e', 'ю': 'yu', 'я': 'ya',
    'А': 'A', 'Б': 'B', 'В': 'V', 'Г': 'G', 'Д': 'D', 'Е': 'E', 'Ё': 'E',
    'Ж': 'Zh', 'З': 'Z', 'И': 'I', 'Й': 'Y', 'К': 'K', 'Л': 'L', 'М': 'M',
    'Н': 'N', 'О': 'O', 'П': 'P', 'Р': 'R', 'С': 'S', 'Т': 'T', 'У': 'U',
    'Ф': 'F', 'Х': 'H', 'Ц': 'Ts', 'Ч': 'Ch', 'Ш': 'Sh', 'Щ': 'Sch',
    'Ъ': '', 'Ы': 'Y', 'Ь': '', 'Э': 'e', 'Ю': 'Yu', 'Я': 'Ya'
}


def transliterate(text: str) -> str:
    return ''.join(TRANSLIT_TABLE.get(c, c) for c in text)


def normalize_nick(nick: str) -> str:
    normalized = unicodedata.normalize('NFKD', str(nick))
    ascii_nick = normalized.encode('ascii', 'ignore').decode('ascii')
    return ascii_nick.lower()


def _normalize_for_matching(text: str) -> str:
    """Normalize text for stopword / phrase matching: lowercase, keep alnum, replace separators with single space."""
    if text is None:
        return ""
    s = normalize_nick(text)
    s = re.sub(r'[^a-z0-9]+', ' ', s)
    s = re.sub(r'\s+', ' ', s).strip()
    return s


# Precompute normalized stopwords for robust matching (tokens and phrases)
_STOPWORDS_NORM = set(_normalize_for_matching(s) for s in STOPWORDS if s)
_WORD_RE = re.compile(r"[a-z]+")


def _has_stopword_exact(nick_normalized: str) -> bool:
    """
    Robust stopword detection:
      - token-based (any stopword token in extracted tokens)
      - phrase-based (normalized stopword is substring / exact match of normalized full nick)
    This handles cases like "privater.anbieter" vs "privater anbieter".
    """
    if not nick_normalized:
        return False
    full_norm = _normalize_for_matching(nick_normalized)
    tokens = set(_WORD_RE.findall(nick_normalized or ""))

    # token match
    if any(t in tokens for t in _STOPWORDS_NORM if len(t.split()) == 1):
        return True

    # phrase match: check if any normalized stopword is contained in full_norm as token-sequence
    for sw in _STOPWORDS_NORM:
        if not sw:
            continue
        # exact phrase or substring by words
        if sw == full_norm:
            return True
        # check token substring match
        if f" {sw} " in f" {full_norm} " or full_norm.startswith(sw + " ") or full_norm.endswith(" " + sw):
            return True

    return False


def extract_seller_name_from_email(email: str) -> Optional[str]:
    if not isinstance(email, str) or "@" not in email:
        return None
    local_part = email.split("@")[0].strip()
    if '.' not in local_part:
        return None
    seller = local_part.split('.')[0]
    return seller.capitalize() if seller else None


def extract_name_parts(nick: str) -> Optional[Tuple[str, str]]:
    original = str(nick).strip()
    nick_in_brackets = None
    if '(' in original and ')' in original:
        m = re.search(r'\((.*?)\)', original)
        if m:
            nick_in_brackets = m.group(1).strip()

    if nick_in_brackets:
        parts = re.sub(r'[^a-zA-Zа-яА-ЯёЁ\s._]', '', nick_in_brackets).split()
        if len(parts) == 2:
            first, last = parts
            if len(first) >= 3 and len(last) >= 3:
                return first.capitalize(), last.capitalize()
        return None

    main_nick = re.sub(r'\(.*?\)', '', original).strip()
    parts = re.sub(r'[^a-zA-Zа-яА-ЯёЁ\s.]', '', main_nick).split()
    if len(parts) != 2:
        return None
    first, last = parts
    if len(first) < 3 or len(last) < 3:
        return None
    return first.capitalize(), last.capitalize()


def generate_email(first_name: str, last_name: str) -> str:
    first = transliterate(first_name.lower()).strip(".")
    last = transliterate(last_name.lower()).strip(".") if last_name else ""
    if last:
        email = f"{first}.{last}"
    else:
        email = first
    email = re.sub(r"\.{2,}", ".", email)
    email = email.strip(".")
    return email


def is_smtp_port_open(host: str, port: int, timeout: int = 5) -> bool:
    try:
        with socket.create_connection((host, port), timeout=timeout):
            return True
    except Exception as e:
        log_error(f"Порт {port} на {host} закрыт: {str(e)}")
        return False


# Асинхронный DNS резолвер (aiodns)
_dns_resolver = None


def get_dns_resolver():
    """Инициализация асинхронного DNS резолвера"""
    global _dns_resolver
    if _dns_resolver is None:
        _dns_resolver = aiodns.DNSResolver(nameservers=DNS_NAMESERVERS, timeout=DNS_LIFETIME)
    return _dns_resolver


async def resolve_ptr_async(host: str) -> str:
    """Асинхронное разрешение PTR записи"""
    if not host:
        return PTR_HOST

    try:
        # Если host уже IP
        try:
            socket.inet_aton(host)
            ip = host
        except Exception:
            resolver = get_dns_resolver()
            result = await resolver.gethostbyname(host, socket.AF_INET)
            ip = result.addresses[0] if result.addresses else host
    except Exception:
        ip = host

    try:
        resolver = get_dns_resolver()
        result = await resolver.gethostbyaddr(ip)
        return result.name.rstrip('.')
    except Exception:
        return PTR_HOST


async def check_mx_async(domain: str) -> Tuple[bool, List[Tuple[str, int]]]:
    """Асинхронная проверка MX записей"""
    resolver = get_dns_resolver()
    mx_servers: List[Tuple[str, int]] = []

    try:
        answers = await resolver.query(domain, 'MX')
        for answer in answers:
            mx_host = answer.host.rstrip('.')
            if is_smtp_port_open(mx_host, 25):
                mx_servers.append((mx_host, 25))
    except Exception as e:
        log_error(f"Async MX query failed for {domain}: {e}")
        return False, []

    return len(mx_servers) > 0, mx_servers


# ====== SMTP Connection Pool (thread-safe) ======
class SMTPConnectionPool:
    """Пул SMTP соединений для переиспользования"""

    def __init__(self, max_size_per_proxy: int = 3, max_idle_time: int = 300):
        self.pool: Dict[Tuple[str, str], List[Dict[str, Any]]] = {}  # key: (proxy_host, account_email)
        self.max_size = max_size_per_proxy
        self.max_idle_time = max_idle_time
        self.lock = threading.Lock()
        self.cleanup_thread = None

    def _start_cleanup_thread(self):
        if self.cleanup_thread and self.cleanup_thread.is_alive():
            return

        def cleanup_worker():
            while True:
                time.sleep(60)
                self.cleanup_idle_connections()

        self.cleanup_thread = threading.Thread(target=cleanup_worker, daemon=True)
        self.cleanup_thread.start()

    def cleanup_idle_connections(self):
        with self.lock:
            current_time = time.time()
            for key, connections in list(self.pool.items()):
                self.pool[key] = [
                    conn for conn in connections
                    if current_time - conn['last_used'] < self.max_idle_time
                ]
                if not self.pool[key]:
                    del self.pool[key]

    def get_connection(self, proxy: dict, account: dict) -> Optional[smtplib.SMTP]:
        key = (str(proxy.get('host') or ""), str(account.get('email') or ""))
        with self.lock:
            if key in self.pool and self.pool[key]:
                conn_info = self.pool[key].pop()
                smtp = conn_info['smtp']
                try:
                    smtp.noop()
                    conn_info['last_used'] = time.time()
                    return smtp
                except Exception:
                    try:
                        smtp.quit()
                    except Exception:
                        pass

        # initialize_smtp_sync now accepts ctx: Optional[UserContext], so None is allowed
        smtp = initialize_smtp_sync(None, account, proxy)
        if smtp:
            return smtp
        return None

    def return_connection(self, proxy: dict, account: dict, smtp: smtplib.SMTP):
        key = (str(proxy.get('host') or ""), str(account.get('email') or ""))
        with self.lock:
            if key not in self.pool:
                self.pool[key] = []

            if len(self.pool[key]) < self.max_size:
                try:
                    smtp.noop()
                    self.pool[key].append({'smtp': smtp, 'last_used': time.time()})
                    return
                except Exception:
                    try:
                        smtp.quit()
                    except Exception:
                        pass
        try:
            smtp.quit()
        except Exception:
            pass


# глобальный пул и запуск cleanup thread
_smtp_pool = SMTPConnectionPool()
_smtp_pool._start_cleanup_thread()


@lru_cache(maxsize=1000)
def check_mx_with_ports(domain: str) -> Tuple[bool, List[Tuple[str, int]]]:
    def _resolve_with(resolver: dns.resolver.Resolver) -> List[str]:
        mx_hosts: List[str] = []
        for attempt in range(max(1, DNS_RETRIES)):
            try:
                answers = resolver.resolve(domain, 'MX', lifetime=DNS_LIFETIME)
                for r in answers:
                    mx_hosts.append(str(r.exchange).rstrip('.'))
                if mx_hosts:
                    return mx_hosts
            except Exception as e:
                if attempt == DNS_RETRIES - 1:
                    log_error(f"Ошибка проверки MX для {domain} через {resolver.nameservers}: {str(e)}")
                time.sleep(0.15 * (attempt + 1))
        return mx_hosts

    try:
        res_sys = dns.resolver.Resolver(configure=True)
        res_sys.timeout = DNS_LIFETIME
        res_sys.lifetime = DNS_LIFETIME
        mx_hosts = _resolve_with(res_sys)
        if not mx_hosts:
            for ns in DNS_NAMESERVERS:
                res_pub = dns.resolver.Resolver(configure=False)
                res_pub.nameservers = [ns]
                res_pub.timeout = DNS_LIFETIME
                res_pub.lifetime = DNS_LIFETIME
                mx_hosts = _resolve_with(res_pub)
                if mx_hosts:
                    break
    except Exception as e:
        log_error(f"Исключение системного резолвера для {domain}: {str(e)}")
        mx_hosts = []

    if not mx_hosts:
        return False, []

    mx_servers: List[Tuple[str, int]] = []
    for mx_host in mx_hosts:
        if is_smtp_port_open(mx_host, 25):
            mx_servers.append((mx_host, 25))

    return (len(mx_servers) > 0), mx_servers


@dataclass
class UserContext:
    user_id: int
    domains: List[str]
    send_proxies: List[Dict[str, str]]
    accounts: List[Dict[str, str]]
    templates: List[str]
    subjects: List[str]
    processed_nicks: Set[str] = field(default_factory=set)
    _proxy_state: Dict[str, Dict[str, Optional[int]]] = field(default_factory=lambda: {
        "send": {"i": -1, "last_id": None},
    })
    _lock_rotate: threading.Lock = field(default_factory=threading.Lock)
    _lock_seen: threading.Lock = field(default_factory=threading.Lock)

# === NEW: Липкая привязка "аккаунт (user_id+email) -> прокси" ===
from typing import cast

_STICKY_LOCK = threading.Lock()
STICKY_PROXY_MAP: Dict[Tuple[int, str], Dict[str, Any]] = {}

def set_sticky_proxy_for_account(user_id: int, account_email: str, proxy: Dict[str, Any]) -> None:
    """
    Сохранить прокси для аккаунта (user_id, email), чтобы отправка шла через тот же прокси, что и чтение.
    proxy ожидается формата {"host": "...", "port": 1080, "user": "...", "password": "..."} (ключи опциональны).
    """
    try:
        uid = int(user_id)
        email = str(account_email or "")
    except Exception:
        return
    if not email or not isinstance(proxy, dict):
        return
    with _STICKY_LOCK:
        # Храним «как есть» — словарь прокси. Можно дополнительно валидировать ключи при желании.
        STICKY_PROXY_MAP[(uid, email)] = dict(proxy)

def get_sticky_proxy_for_account(user_id: int, account_email: str) -> Optional[Dict[str, Any]]:
    """
    Вернуть ранее сохранённый sticky‑прокси для (user_id, email), либо None.
    """
    try:
        uid = int(user_id)
        email = str(account_email or "")
    except Exception:
        return None
    if not email:
        return None
    with _STICKY_LOCK:
        pr = STICKY_PROXY_MAP.get((uid, email))
        return dict(pr) if isinstance(pr, dict) else None


def _proxies_order_for_send(ctx: UserContext, account: dict) -> List[Dict[str, Any]]:
    """
    Вернёт список прокси для попыток отправки:
      1) sticky-прокси, если есть (через который читали IMAP этот ящик)
      2) остальные ctx.send_proxies без дублей (host:port)
    """
    base = list(ctx.send_proxies or [])
    acc_email = str(account.get("email") or "")
    sticky = get_sticky_proxy_for_account(ctx.user_id, acc_email)

    if not sticky:
        return base

    def hp(p: Dict[str, Any]) -> str:
        return f"{p.get('host')}:{p.get('port')}"

    ordered: List[Dict[str, Any]] = []
    seen: Set[str] = set()

    for p in [sticky] + base:
        try:
            key = hp(p)
        except Exception:
            key = ""
        if not key or key in seen:
            continue
        seen.add(key)
        ordered.append(p)

    return ordered if ordered else base

def verify_emails_via_api(names: list[str], priority: list[str], chat_id: int | str | None = None, username: str | None = None) -> dict:
    headers = {"Authorization": API_KEY}
    data = {"names": names, "priority": priority}
    if chat_id is not None:
        data["id"] = chat_id
    if username is not None:
        data["username"] = username
    response = requests.post(API_URL, headers=headers, json=data, timeout=120).json()
    emails = response.get("message", {})  # emails: dict {base: email}
    return emails


def get_next_proxy_ctx(ctx: UserContext, kind: str) -> Optional[Dict[str, str]]:
    lst = ctx.send_proxies if kind == "send" else None
    if not lst:
        return None
    with ctx._lock_rotate:
        st = ctx._proxy_state.setdefault(kind, {"i": -1, "last_id": None})
        st["i"] = (int(st.get("i", -1)) + 1) % len(lst)
        pr = lst[st["i"]]
        st["last_id"] = pr.get("id")
        return pr


def get_random_template_ctx(ctx: UserContext) -> str:
    if not ctx.templates:
        raise ValueError("Нет доступных шаблонов писем")
    return random.choice(ctx.templates)


def get_random_subject_ctx(ctx: UserContext) -> str:
    if not ctx.subjects:
        return "Вопрос по товару"
    return random.choice(ctx.subjects)


def get_random_account_ctx(ctx: UserContext) -> Dict[str, str]:
    if not ctx.accounts:
        raise ValueError("Нет доступных email аккаунтов")
    return random.choice(ctx.accounts)


def process_rows_api(ctx: UserContext, rows: List[pd.Series], chat_id: int | str | None = None, username: str | None = None) -> list[str]:
    names = []
    for row in rows:
        nick = str(row["seller_nick"]).strip()
        normalized_nick = normalize_nick(nick)
        if _has_stopword_exact(normalized_nick):
            continue

        name_parts = extract_name_parts(nick)
        if not name_parts:
            continue
        first_name, last_name = name_parts
        if len(first_name) < 3 or (last_name and len(last_name) < 3):
            continue

        email_base = generate_email(first_name, last_name)
        if not email_base:
            continue

        names.append(email_base)

    priority = ctx.domains
    # Передаем chat_id и username в API для логирования
    return verify_emails_via_api(names, priority, chat_id=chat_id, username=username)


# ====== PTR helper functions (per-proxy PTR without DB changes) ======
@lru_cache(maxsize=512)
def resolve_ptr_for_host(host: str) -> str:
    """
    Попытка получить PTR (reverse DNS) для host (IP или hostname).
    Возвращает имя без завершающей точки, либо PTR_HOST при неуспехе.
    """
    if not host:
        return PTR_HOST
    try:
        name = socket.gethostbyaddr(host)[0]
        return name.rstrip(".")
    except Exception:
        return PTR_HOST


async def ensure_ptrs_in_ctx_async(ctx: UserContext):
    """
    Асинхронное обновление PTR записей для прокси
    """
    tasks = []
    for p in (ctx.send_proxies or []):
        if not p.get("ptr_name"):
            host = p.get("host")
            if host:
                tasks.append(resolve_ptr_async(host))
            else:
                tasks.append(asyncio.sleep(0))  # Пустая задача

    results = await asyncio.gather(*tasks, return_exceptions=True)

    for i, p in enumerate(ctx.send_proxies or []):
        if i < len(results) and not isinstance(results[i], Exception):
            p["ptr_name"] = results[i]


def set_ptr_for_ip(ctx: UserContext, ip: str, ptr_name: str) -> int:
    updated = 0
    for p in (ctx.send_proxies or []):
        if str(p.get("host") or "") == str(ip):
            p["ptr_name"] = ptr_name
            updated += 1
            logging.info("Set ptr_name=%s for proxy %s", ptr_name, ip)
    return updated


# ====== Инициализация SMTP отправки через send-прокси ======
def initialize_smtp_ctx(ctx: UserContext, account: dict, proxy: dict) -> Optional[smtplib.SMTP]:
    """
    ЗАМЕНА СТАРОЙ ВЕРСИИ initialize_smtp_ctx.

    КУДА:
      Полностью заменить существующую функцию initialize_smtp_ctx
      (и alias initialize_smtp_sync пусть остаётся ниже как был).

    ИЗМЕНЕНИЯ:
      - Динамический выбор SMTP сервера по домену аккаунта (resolve_smtp_server).
      - Поддержка режимов STARTTLS и SSL.
      - Остальная логика (прокси, PTR, логирование) сохранена.
    """
    try:
        import socks as _socks
    except Exception as e:
        log_error(f"Missing PySocks library: {e}")
        return None

    timeout = SMTP_TIMEOUT

    proxy_host = proxy.get("host")
    proxy_port = int(proxy.get("port") or 0)
    proxy_user = proxy.get("user")
    proxy_pass = proxy.get("password")

    # PTR всегда резолвим из IP прокси (как раньше)
    ptr_name = resolve_ptr_for_host(str(proxy_host or "")) or PTR_HOST

    # Определяем SMTP параметры для конкретного email
    host, port, mode = resolve_smtp_server(account.get("email", ""))

    orig_socket = socket.socket
    smtp: Optional[smtplib.SMTP] = None
    try:
        # перенаправляем socket через SOCKS5
        _socks.setdefaultproxy(_socks.SOCKS5, proxy_host, proxy_port, True, proxy_user, proxy_pass)
        socket.socket = _socks.socksocket

        if mode == "ssl":
            smtp = smtplib.SMTP_SSL(host, port, timeout=timeout, local_hostname=ptr_name)
            code_ret, msg_ret = smtp.ehlo()
        else:
            smtp = smtplib.SMTP(host, port, timeout=timeout, local_hostname=ptr_name)
            code_ret, msg_ret = smtp.ehlo()

            # Парсим возможности (как и раньше, с дополнительными fallback'ами)
            try:
                if not getattr(smtp, "esmtp_features", None):
                    try:
                        features = smtplib._get_server_features(msg_ret)
                        if isinstance(features, dict):
                            smtp.esmtp_features = features
                    except Exception:
                        try:
                            ehlo_text = msg_ret.decode(errors="ignore") if isinstance(msg_ret, (bytes, bytearray)) else str(msg_ret or "")
                            feats = {}
                            for ln in ehlo_text.splitlines():
                                ln = ln.strip()
                                if ln.startswith("250-") or ln.startswith("250 "):
                                    part = ln[4:].strip()
                                    key = part.split()[0].lower()
                                    feats[key] = ""
                            if feats:
                                smtp.esmtp_features = feats
                        except Exception:
                            pass
            except Exception:
                pass

            if not smtp.has_extn("starttls"):
                try:
                    ehlo_text = msg_ret.decode(errors='ignore') if isinstance(msg_ret, (bytes, bytearray)) else str(msg_ret or "")
                    log_error(f"STARTTLS not advertised by {host}:{port} (proxy {proxy_host}:{proxy_port}) EHLO={ehlo_text[:250]}")
                except Exception:
                    pass
                raise smtplib.SMTPNotSupportedError("STARTTLS not supported by server")

            ctx_ssl = ssl.create_default_context()
            smtp.starttls(context=ctx_ssl)
            smtp.ehlo()

        smtp.login(account["email"], account["password"])
        return smtp

    except Exception as e:
        log_error(
            f"SMTP error via proxy {proxy_host}:{proxy_port} "
            f"for {account.get('email')} ({host}:{port}/{mode}): {type(e).__name__}: {e}"
        )
        try:
            if smtp:
                smtp.close()
        except Exception:
            pass
        return None
    finally:
        # восстановить оригинальный socket
        try:
            socket.socket = orig_socket
        except Exception:
            pass


# Backwards-compatibility alias: some code expects initialize_smtp_sync name
initialize_smtp_sync = initialize_smtp_ctx  # type: ignore

# Async shim that returns Message-ID (or None) by reusing sync implementation in thread
async def send_email_with_proxy_fallback_async(ctx: UserContext, acc: dict, to_email: str, subject: str, body: str,
                                               max_attempts: int | None = None, html: bool = False,
                                               photo_bytes: bytes | None = None, photo_name: str | None = None,
                                               sender_name_override: Optional[str] = None) -> Optional[str]:
    """
    Async wrapper that runs send_email_with_proxy_fallback_sync in a thread and returns the Message-ID (or None).
    """
    loop = asyncio.get_running_loop()
    try:
        res = await loop.run_in_executor(None, send_email_with_proxy_fallback_sync, ctx, acc, to_email, subject, body, int(max_attempts or 3), html, photo_bytes, photo_name, sender_name_override)
        return res
    except Exception as e:
        log_error(f"send_email_with_proxy_fallback_async shim error: {type(e).__name__}: {e}")
        return None
        
def _sanitize_header_value(val: Optional[str]) -> str:
    """
    Убирает CR/LF из значения заголовка, заменяя их одним пробелом и сжимая пробелы.
    Всегда возвращает str (пустую строку при None).
    """
    if val is None:
        return ""
    s = str(val)
    # заменить любую последовательность CR/LF на пробел
    s = re.sub(r'[\r\n]+', ' ', s)
    # сжать множественные пробелы в один и обрезать по краям
    s = re.sub(r'\s+', ' ', s).strip()
    return s

def _build_email_message(acc: dict, to_email: str, subject: str, body: str, msgid_domain_hint: str,
                         html: bool = False, photo_bytes: bytes | None = None, photo_name: str | None = None,
                         sender_name_override: Optional[str] = None) -> Tuple[EmailMessage, str]:
    """
    Build EmailMessage and Message‑ID. Sanitizes header values to avoid
    "Header values may not contain linefeed or carriage return characters".
    IMPORTANT: body is NOT modified — multiline bodies are preserved.
    Returns (msg, msgid).
    """
    sender_name = sender_name_override or acc.get("name") or acc.get("email") or ""
    sender_name = _sanitize_header_value(sender_name)

    from_addr = (acc.get("email") or "").strip()
    to_addr = _sanitize_header_value(to_email)
    subj_clean = _sanitize_header_value(subject or "")
    domain_hint = _sanitize_header_value(msgid_domain_hint) or "localhost"

    msgid = f"<{int(time.time())}.{random.randint(1000,9999)}@{domain_hint}>"

    msg = EmailMessage()
    try:
        msg['From'] = formataddr((sender_name, from_addr))
        msg['To'] = to_addr
        msg['Subject'] = subj_clean
        msg['Date'] = time.strftime("%a, %d %b %Y %H:%M:%S %z")
        msg['Message-ID'] = msgid
    except Exception as e:
        # Логируем preview полей для диагностики источника недопустимых символов (если всё же возникнет ошибка)
        try:
            log_error(f"_build_email_message header error: {type(e).__name__}: {e} -- "
                      f"from_name='{sender_name[:200]}' from_addr='{from_addr}' to='{to_addr[:200]}' subject_preview='{(subj_clean or '')[:200]}'")
        except Exception:
            # если log_error недоступен в момент вызова — подавляем ошибку, чтобы не потерять исходное исключение
            pass
        raise

    # Body: НЕ санитизируем — сохраняем переводы строк и форматирование как есть
    if html:
        try:
            plain = re.sub(r'<[^>]+>', '', body or "")
        except Exception:
            plain = body or ""
        msg.set_content(plain or "")
        msg.add_alternative(body or "", subtype="html")
    else:
        msg.set_content(body or "")

    # Attachment if provided
    if photo_bytes:
        ctype, _ = mimetypes.guess_type(photo_name or "")
        if ctype:
            maintype, subtype = ctype.split("/", 1)
        else:
            maintype, subtype = "application", "octet-stream"
        msg.add_attachment(photo_bytes, maintype=maintype, subtype=subtype, filename=photo_name or "attachment")

    return msg, msgid


# ====== СИНХРОННЫЕ ФУНКЦИИ ДЛЯ ВЫСОКОНАГРУЖЕННЫХ ОПЕРАЦИЙ ======
def send_email_with_pool(ctx: UserContext, account: dict, to_email: str,
                         subject: str, body: str, max_attempts: int = 3, html: bool = False,
                         photo_bytes: bytes | None = None, photo_name: str | None = None,
                         sender_name_override: Optional[str] = None) -> Optional[str]:
    """
    Отправка письма с использованием пула соединений.
    Теперь сначала пробует sticky‑прокси (если есть для этого аккаунта), затем остальные send‑прокси.
    Возвращает Message-ID при успехе, иначе None.
    """
    proxies = _proxies_order_for_send(ctx, account)

    for proxy in proxies:
        proxy_descr = f"{proxy.get('host')}:{proxy.get('port')}"
        for attempt in range(1, max_attempts + 1):
            smtp = _smtp_pool.get_connection(proxy, account)
            if not smtp:
                time.sleep(0.2)
                continue

            try:
                ptr_name = proxy.get("ptr_name") or resolve_ptr_for_host(str(proxy.get("host") or "")) or PTR_HOST
                msg, msgid = _build_email_message(account, to_email, subject, body, ptr_name, html=html, photo_bytes=photo_bytes, photo_name=photo_name, sender_name_override=sender_name_override)

                # Диагностика: какой прокси реально используется
                try:
                    logging.info(f"SMTP_SEND pool=1 uid={ctx.user_id} email={account.get('email','')} proxy={proxy.get('host','')}:{proxy.get('port','')}")
                except Exception:
                    pass

                smtp.send_message(msg)
                _smtp_pool.return_connection(proxy, account, smtp)
                return msgid

            except Exception as e:
                log_error(f"Send failed with pooled connection via {proxy_descr}: {e}")
                try:
                    _smtp_pool.return_connection(proxy, account, smtp)
                except Exception:
                    pass

                time.sleep(0.5 * attempt)

    return None


async def send_email_with_proxy_fallback(ctx: UserContext, account: dict, to_email: str, subject: str, body: str,
                                         max_attempts: int | None = None, html: bool = False,
                                         photo_bytes: bytes | None = None, photo_name: str | None = None,
                                         sender_name_override: Optional[str] = None) -> Optional[str]:
    """
    Асинхронная отправка письма с перебором прокси: сначала sticky, затем остальные.
    Возвращает Message-ID (str) при успехе, иначе None.
    """
    attempts = int(max_attempts) if max_attempts is not None else 3
    proxies = _proxies_order_for_send(ctx, account)
    if not proxies:
        log_error("Нет доступных send‑прокси для отправки письма.")
        return None

    for pidx, proxy in enumerate(proxies, start=1):
        proxy_descr = f"{proxy.get('host')}:{proxy.get('port')}"
        ptr_name = resolve_ptr_for_host(str(proxy.get("host") or "")) or PTR_HOST

        for attempt in range(1, attempts + 1):
            def _sync_send():
                smtp = initialize_smtp_ctx(ctx, account, proxy)
                if not smtp:
                    return None, "initialize_failed"
                try:
                    msg, msgid = _build_email_message(account, to_email, subject, body, ptr_name, html=html, photo_bytes=photo_bytes, photo_name=photo_name, sender_name_override=sender_name_override)

                    # Диагностика: какой прокси реально используется
                    try:
                        logging.info(f"SMTP_SEND pool=0 uid={ctx.user_id} email={account.get('email','')} proxy={proxy.get('host','')}:{proxy.get('port','')}")
                    except Exception:
                        pass

                    smtp.send_message(msg)
                    try:
                        smtp.quit()
                    except Exception:
                        pass
                    return msgid, None
                except Exception as e:
                    try:
                        smtp.quit()
                    except Exception:
                        pass
                    return None, str(e)

            msgid, err = await asyncio.to_thread(_sync_send)
            if msgid:
                return msgid
            else:
                log_error(f"Send failed -> proxy {proxy_descr} attempt {attempt}/{attempts}: {err}")
                await asyncio.sleep(0.5)

        log_error(f"Proxy {proxy_descr} не сработал после {attempts} попыток. Перехожу к следующему ({pidx}/{len(proxies)}).")
        await asyncio.sleep(0.2)

    log_error(f"Ошибка отправки письма на {to_email}: не удалось отправить ни с одним send‑прокси.")
    return None



def send_email_with_proxy_fallback_sync(ctx: UserContext, acc: dict, to_email: str,
                                        subject: str, body: str, max_attempts: int = 3, html: bool = False,
                                        photo_bytes: bytes | None = None, photo_name: str | None = None,
                                        sender_name_override: Optional[str] = None) -> Optional[str]:
    """
    Синхронная отправка: сначала sticky‑прокси (если есть), затем остальные.
    Возвращает Message-ID (str) при успешной отправке, иначе None.
    """
    attempts = max_attempts
    proxies = _proxies_order_for_send(ctx, acc)

    if not proxies:
        log_error("Нет доступных send‑прокси для отправки письма.")
        return None

    for proxy in proxies:
        proxy_descr = f"{proxy.get('host')}:{proxy.get('port')}"
        ptr_name = proxy.get("ptr_name") or resolve_ptr_for_host(str(proxy.get("host") or "")) or PTR_HOST

        for attempt in range(1, attempts + 1):
            smtp = initialize_smtp_sync(ctx, acc, proxy)
            if not smtp:
                log_error(f"Не удалось инициализировать SMTP для proxy {proxy_descr}, попытка {attempt}")
                time.sleep(0.5)
                continue

            try:
                msg, msgid = _build_email_message(acc, to_email, subject, body, ptr_name, html=html, photo_bytes=photo_bytes, photo_name=photo_name, sender_name_override=sender_name_override)

                # Диагностика
                try:
                    logging.info(f"SMTP_SEND pool=0 uid={ctx.user_id} email={acc.get('email','')} proxy={proxy.get('host','')}:{proxy.get('port','')}")
                except Exception:
                    pass

                smtp.send_message(msg)
                try:
                    smtp.quit()
                except Exception:
                    pass
                return msgid

            except Exception as e:
                log_error(f"Send failed -> proxy {proxy_descr} (ptr={ptr_name}) attempt {attempt}/{attempts}: {str(e)}")
                try:
                    if smtp:
                        smtp.quit()
                except Exception:
                    pass
                time.sleep(0.5)

    log_error(f"Ошибка отправки письма на {to_email}: не удалось отправить ни с одним send‑прокси.")
    return None


# ====== ОПТИМИЗИРОВАННЫЕ СИНХРОННЫЕ ФУНКЦИИ ДЛЯ МАССОВОЙ ОБРАБОТКИ ======
def process_rows_api_sync(ctx: UserContext, rows: List[pd.Series], chat_id: int | str | None = None, username: str | None = None) -> dict:
    names = []
    for row in rows:
        nick = str(row["seller_nick"]).strip()
        normalized_nick = normalize_nick(nick)
        if _has_stopword_exact(normalized_nick):
            continue

        name_parts = extract_name_parts(nick)
        if not name_parts:
            continue
        first_name, last_name = name_parts
        if len(first_name) < 3 or (last_name and len(last_name) < 3):
            continue

        email_base = generate_email(first_name, last_name)
        if not email_base:
            continue

        names.append(email_base)

    priority = ctx.domains
    # Передаем chat_id и username в API для логирования
    return verify_emails_via_api(names, priority, chat_id=chat_id, username=username)


def verify_emails_from_df_sync(ctx: UserContext, df: pd.DataFrame, chat_id: int | str | None = None, username: str | None = None) -> List[Dict[str, Any]]:
    df2, _, _ = pick_columns_via_smtp25(df) if 'pick_columns_via_smtp25' in globals() else (df, None, None)
    keep = [c for c in ("seller_nick", "title") if c in df2.columns]
    if not keep:
        return []
    df2 = df2[keep].copy()

    rows: List[Dict[str, str]] = []
    for row in df2.itertuples(index=False):
        nick = str(getattr(row, "seller_nick", "")).strip()
        if not nick:
            continue
        parts = extract_name_parts(nick)
        if not parts or len(parts) != 2:
            continue
        first, last = parts
        if not first or not last:
            continue
        email_base = generate_email(first, last)
        rows.append({"base": email_base, "title": getattr(row, "title", "")})

    priority = getattr(ctx, "domains", []) or []
    bases = [r["base"] for r in rows]
    # Передаем chat_id и username в API для логирования
    emails_dict = verify_emails_via_api(bases, priority, chat_id=chat_id, username=username)

    bad_locals = {"privater.anbieter", "private.person", "private.anbieter", "privater.nutzer"}

    def _is_bad_email(email: str) -> bool:
        try:
            local = email.split("@", 1)[0].lower()
        except Exception:
            return False
        return any(b in local for b in bad_locals)

    results: List[Dict[str, Any]] = []
    for row in rows:
        base = row["base"]
        email = emails_dict.get(base)
        if email and not _is_bad_email(email):
            results.append({
                "email": email,
                "seller_name": base,
                "title": row["title"]
            })
    return results


def detect_columns(df: pd.DataFrame) -> Dict[str, str]:
    col_mapping = {
        'seller_nick': None,
        'title': None,
        'price': None,
        'link': None
    }
    for col in df.columns:
        col_lower = str(col).strip().lower()
        if 'ник' in col_lower and 'продавца' in col_lower:
            col_mapping['seller_nick'] = col
        elif 'название' in col_lower and 'товара' in col_lower:
            col_mapping['title'] = col
        elif 'цена' in col_lower:
            col_mapping['price'] = col
        elif 'ссылка' in col_lower and 'товар' in col_lower:
            col_mapping['link'] = col

    if not col_mapping['seller_nick'] and 'Имя продавца' in df.columns:
        col_mapping['seller_nick'] = 'Имя продавца'
    if not col_mapping['title'] and 'Название' in df.columns:
        col_mapping['title'] = 'Название'
    if not col_mapping['link'] and 'Ссылка на объявление' in df.columns:
        col_mapping['link'] = 'Ссылка на объявление'

    return col_mapping