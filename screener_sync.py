#!/usr/bin/env python3
"""
screener_sync.py — update the screener.in + MoneyWorks4Me data without the browser.

A Python port of the SundarRocks Suite extension's seven screener.in scrapers
(sync/scrapers.js + sync/extractors.js). Same pages, same columns, same
parsing, same "stop when caught up" rules, so the files it writes are the files
the extension writes and the Terminal reads them unchanged.

    Source            Page                          File                     How
    latestResults     /results/latest/              Results.parquet          merge by ticker
    upcomingResults   /upcoming-results/            Upcoming_Result.parquet  rewrite
    bulkTrades        /trades/bulk/                 BulkTrades.parquet       prepend
    blockTrades       /trades/block/                BlockTrades.parquet      prepend
    sastTrades        /trades/sast/                 SastTrades.parquet       prepend
    insiderTrades     /trades/insiders/             InsiderTrades.parquet    prepend
    news              /announcements/               NSE_news.parquet         prepend
    mw4meNews         moneyworks4me.com company news news.parquet             prepend (no login)
    trendlyneNews     trendlyne.com market insights  insights.parquet         prepend (no login)
    surveillance      NSE ASM/ESM/GSM + SME lists    SURVEILLANCE.parquet     rewrite (no login)
    trendlyneSheet    insights.parquet (no website)  → Sheet TrendlyneNews    prepend (Sheets only)
      Trendlyne shows GitHub's servers a "Human Verification" page, so the
      extension fetches it from home; this copies its new rows to the Sheet.

Two targets, like the extension: the parquet files in this repo (GitHub) and
the Google Sheets (service account from the GOOGLE_CREDENTIALS secret). Each
keeps its own "up to" point, so a Sheet that is behind or ahead of the parquet
still ends up right. A Sheets problem never blocks the GitHub update.

Once a day per source: a source that finished today (IST) — every target
written — is recorded in screener_sync_state.json and skipped by any later run
that day, so a re-run only does what is left. --force ignores this.

Two phases, so a GitHub write can be safely repeated:
    scrape  log in, read pages, save what is new to a pending JSON file
    apply   add the pending rows to the parquet files on disk
The workflow runs both; if the push is rejected because the files changed
meanwhile (the extension wrote to the repo), it resets to the new files and
runs `apply` again. Rows already present are skipped, so nothing doubles.

Safety rules
  * A source that fails part-way writes nothing: prepending only the newest
    pages would leave a hole in the history that the next run cannot see.
  * Page 1 with no rows, or rows whose dates/columns no longer parse, means
    screener.in changed its layout: that source stops instead of saving junk.
  * 403 / 429 / Cloudflare page: the whole run stops at once, no hammering.
  * "today" / "yesterday" are Indian dates (the GitHub runner is on UTC).
  * Every parquet is written to a temp file, read back and checked, then
    swapped in, so a crash can never leave a half-written file.
  * The password is only ever sent to screener.in's login form. It is never
    printed, logged or saved.

Usage
    python screener_sync.py run                     # scrape + apply, all sources
    python screener_sync.py run --sources bulk,news
    python screener_sync.py scrape --out pending.json
    python screener_sync.py apply pending.json
    python screener_sync.py run --dry-run --max-pages 1 --save-html html/   # test: writes nothing

Login: SCREENER_USERNAME / SCREENER_PASSWORD environment variables (GitHub
secrets in the workflow). Run locally without them and it asks for them.
Google Sheets: GOOGLE_CREDENTIALS = the whole creds.json text. Not set →
GitHub only. --no-sheets leaves the Sheets alone.

Exit codes: 0 all good · 1 some sources failed · 2 nothing done (login failed,
blocked, bad arguments).
"""

from __future__ import annotations

import argparse
import copy
import csv
import io
import json
import os
import random
import re
import sys
import tempfile
import time
from datetime import datetime, timedelta, timezone
from urllib.parse import urljoin, urlparse

import pyarrow as pa
import pyarrow.parquet as pq
import requests
from bs4 import BeautifulSoup, Comment, NavigableString, Tag

BASE = 'https://www.screener.in'
MW4ME = 'https://www.moneyworks4me.com'
TRENDLYNE = 'https://trendlyne.com'
# www.nseindia.com/api/report* now answers 301 → www.nseindia.in, which serves
# the CSV directly. The SME list is a static file on NSE's archive server.
NSE_REPORTS = 'https://www.nseindia.in/api/report{}?csv=true'
NSE_SME = 'https://nsearchives.nseindia.com/emerge/corporates/content/SME_EQUITY_L.csv'
IST = timezone(timedelta(hours=5, minutes=30))     # India has no DST
UA = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
      '(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36')

# Pacing, in seconds: the extension's own defaults (sync/config.js → pacing).
PAGE_DELAY = (8.0, 14.0)          # results / trades / news
FAST_PAGE_DELAY = (5.0, 10.0)     # upcoming results
BETWEEN_SOURCES = (20.0, 30.0)

GH = os.environ.get('GITHUB_ACTIONS') == 'true'


# ── Logging ────────────────────────────────────────────────────────────────

def log(msg: str) -> None:
    print(msg, flush=True)


def warn(msg: str) -> None:
    print(f'::warning::{msg}' if GH else f'WARNING: {msg}', flush=True)


def error(msg: str) -> None:
    print(f'::error::{msg}' if GH else f'ERROR: {msg}', flush=True)


# ── Errors ─────────────────────────────────────────────────────────────────

class LoginError(Exception):
    """Cannot log in: stop the whole run."""


class BlockedError(Exception):
    """screener.in is refusing us (403/429/challenge): stop the whole run."""


class SourceError(Exception):
    """This source failed; the others carry on."""


class LayoutError(SourceError):
    """The page no longer looks like what the parser expects."""


# ── Helpers ported from sync/engine.js ─────────────────────────────────────

_NUM_RE = re.compile(r'^[+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?$')
_DATE_FORMATS = ('%d %b %Y', '%d %B %Y', '%b %d %Y', '%B %d %Y', '%Y %m %d', '%d %m %Y')


def _canon_number(s: str) -> str:
    f = float(s)
    if f.is_integer() and abs(f) < 1e21:
        return str(int(f))
    return repr(f)


def _canon_date(s: str) -> str | None:
    s = re.sub(r'\s+', ' ', s.replace('-', ' ').replace('/', ' ').replace(',', ' ')).strip()
    for fmt in _DATE_FORMATS:
        try:
            return 'D' + datetime.strptime(s, fmt).strftime('%Y%m%d')
        except ValueError:
            pass
    return None


def fingerprint(row: dict, cols: list[str]) -> str:
    """Same idea as engine.js fingerprint(): dates by day, numbers by value
    ("290.00" == "290", "1,379,310" == "1379310"), text case-insensitive."""
    out = []
    for c in cols:
        val = str(row.get(c) if row.get(c) is not None else '').strip()
        if c == 'Date':
            d = _canon_date(val)
            if d:
                out.append(d)
                continue
        no_commas = val.replace(',', '')
        if no_commas and _NUM_RE.match(no_commas):
            out.append(_canon_number(no_commas))
            continue
        out.append(val.lower())
    return '|||'.join(out)


def is_invalid_ticker(t) -> bool:
    t = str(t or '').strip()
    return not t or t.isdigit()


def ticker_from_href(href: str) -> str:
    return href.split('/company/')[1].split('/')[0] if '/company/' in href else ''


def text(el) -> str:
    """DOM textContent (all descendant text, no separator)."""
    return el.get_text() if el is not None else ''


def ist_today() -> datetime:
    return datetime.now(IST)


def _d_mon_y(d: datetime, pad: bool) -> str:
    day = f'{d.day:02d}' if pad else str(d.day)
    return f'{day}-{d.strftime("%b")}-{d.year}'


def _relative_day(raw: str, pad: bool) -> str | None:
    if re.search(r'today', raw, re.I):
        return _d_mon_y(ist_today(), pad)
    if re.search(r'yesterday', raw, re.I):
        return _d_mon_y(ist_today() - timedelta(days=1), pad)
    return None


_MONTHS = {m: f'{i:02d}' for i, m in enumerate(
    ['jan', 'feb', 'mar', 'apr', 'may', 'jun', 'jul', 'aug', 'sep', 'oct', 'nov', 'dec'], 1)}


def _day_mon_year(raw: str):
    """(day, 'Mon', year) from '14 Dec 2026', '14 December 2026' or
    'Dec 14, 2026' / 'December 14, 2026' — screener shows all of these."""
    m = re.search(r'(\d{1,2})\s+([A-Za-z]{3,})\.?\s+(\d{4})', raw)
    if m:
        d, mon, y = m.group(1), m.group(2), m.group(3)
    else:
        m = re.search(r'([A-Za-z]{3,})\.?\s+(\d{1,2}),?\s+(\d{4})', raw)
        if not m:
            return None
        mon, d, y = m.group(1), m.group(2), m.group(3)
    mon = mon[:3].capitalize()
    if mon.lower() not in _MONTHS:
        return None
    return int(d), mon, y


def _norm_date(raw, pad: bool) -> str:
    raw = (raw or '').strip()
    dmy = _day_mon_year(raw)
    if dmy:
        d, mon, y = dmy
        return f'{d:02d}-{mon}-{y}' if pad else f'{d}-{mon}-{y}'
    return _relative_day(raw, pad=pad) or raw


def norm_date_trades(raw) -> str:
    """→ '14-Dec-2026' (bulk / block / sast)."""
    return _norm_date(raw, pad=False)


def norm_date_insider(raw) -> str:
    """→ '14-Dec-2026'. The extension saved '14 December 2026' unchanged when
    screener showed that form; it is normalised here (dedup matches both)."""
    return _norm_date(raw, pad=False)


def norm_date_news(raw) -> str:
    """→ '05-Dec-2026'."""
    return _norm_date(raw, pad=True)


# ── Page extractors (ported from sync/extractors.js) ───────────────────────
# Each returns (rows, empty). The browser builds the DOM with the HTML5
# algorithm (implicit <tbody>, etc.); html5lib does the same, so the CSS
# selectors match exactly what they match in the extension.

def extract_latest_results(soup: BeautifulSoup):
    containers = soup.select('div.flex-row.flex-space-between')
    if not containers:
        return [], True

    def get_metric(container, label):
        for s in container.find_all('span'):
            if label in text(s):
                v = s.select_one('span.strong')
                return text(v).replace(',', '').strip() if v else ''
        return ''

    def get_row_data(tab, attr):
        tr = tab.select_one(f'tr[{attr}]')
        if not tr:
            return ['', '', '']
        tds = tr.find_all('td')
        if len(tds) > 4:
            return [re.sub('[₹,]', '', text(tds[i])).strip() for i in (2, 3, 4)]
        return ['', '', '']

    rows = []
    for c in containers:
        name_tag = c.select_one('a.font-weight-500')
        if not name_tag:
            continue
        href = name_tag.get('href') or ''
        row = {
            'Company': text(name_tag).strip(), 'Ticker': ticker_from_href(href),
            'Link': f'{BASE}{href}',
            'Price (Rs)': get_metric(c, 'Price'), 'M.Cap (Cr)': get_metric(c, 'M.Cap'),
            'P/E': get_metric(c, 'PE'),
        }
        sib = c.find_next_sibling()
        while sib is not None and not (sib.name == 'div' and 'responsive-holder' in (sib.get('class') or [])):
            sib = sib.find_next_sibling()
        if sib is not None:
            thead = sib.select_one('thead')
            ths = thead.find_all('th') if thead else []
            for i, key in ((2, 'Current'), (3, 'Previous'), (4, 'YoY')):
                row[f'Qtr Name ({key})'] = text(ths[i]).strip() if len(ths) > i else ''
            for attr, name in (('data-sales', 'Sales'), ('data-ebidt', 'EBIDT'),
                               ('data-net-profit', 'Net Profit'), ('data-eps', 'EPS')):
                v = get_row_data(sib, attr)
                row[f'{name} (Current)'], row[f'{name} (Previous)'], row[f'{name} (YoY Qtr)'] = v
        rows.append(row)
    return rows, False


def extract_upcoming_results(soup: BeautifulSoup):
    data_rows = [tr for tr in soup.find_all('tr') if tr.select_one('th.field-company_display')]
    rows = []
    for tr in data_rows:
        name_tag = tr.select_one('a.font-weight-500')
        if not name_tag:
            continue
        date_td = tr.select_one('td.field-result_date')
        href = name_tag.get('href') or ''
        ticker = ticker_from_href(href).replace("'", '').strip()
        span = name_tag.select_one('span.ink-900')
        company = text(span or name_tag).strip()
        result_date = ''
        if date_td is not None:
            raw = text(date_td).strip()
            m = re.search(r'(\d{1,2})\s+(\w+)\s+(\d{4})', raw, re.ASCII)
            if m:
                result_date = f'{m.group(3)}-{_MONTHS.get(m.group(2)[:3].lower(), "00")}-{m.group(1).zfill(2)}'
            else:
                result_date = raw
        rows.append({'Company': company, 'Ticker': ticker,
                     'Link': f'{BASE}{href}' if href.startswith('/') else href,
                     'Result Date': result_date})
    return rows, len(data_rows) == 0


def upcoming_last_page(soup: BeautifulSoup) -> int | None:
    """Highest page number in the pagination bar, or None if there is none."""
    nums = []
    for el in soup.select('.pagination .active, .pagination a'):
        t = text(el).strip()
        if t.isdigit():
            nums.append(int(t))
    return max(nums) if nums else None


def _trade_rows(soup: BeautifulSoup):
    table = soup.find('table')
    tbody = table.find('tbody') if table else None
    return tbody.find_all('tr') if tbody else []


def _trade_base(tr):
    company_th = tr.select_one('th.field-company_display')
    if not company_th:
        return None
    company_a = company_th.select_one('a.font-weight-500')
    if not company_a:
        return None
    href = company_a.get('href') or ''
    span = company_a.find('span')
    return {
        'Company': text(span or company_a).strip(),
        'Company Link': f'{BASE}{href}' if href else '',
        'Ticker': ticker_from_href(href),
    }


def _date_cell(td):
    if td is None:
        return ''
    return text(td.select_one('span.sub') or td)


def extract_trade_table(soup: BeautifulSoup, kind: str):
    """Bulk / block / SAST tables."""
    trs = _trade_rows(soup)
    rows = []
    for tr in trs:
        base = _trade_base(tr)
        if base is None:
            continue
        tds = tr.find_all('td')
        td = lambda i: tds[i] if len(tds) > i else None   # noqa: E731

        if kind == 'sast':
            type_short = type_detail = ''
            if td(2) is not None:
                outer = td(2).select_one('span.sub')
                if outer:
                    bold = outer.select_one('span.font-weight-500')
                    type_short = text(bold).strip() if bold else ''
                    type_detail = text(outer).replace(type_short, '', 1).strip()
                else:
                    type_short = text(td(2)).strip()
            percent = quantity = ''
            if td(3) is not None:
                strong, small = td(3).find('strong'), td(3).find('small')
                if strong:
                    percent = text(strong).strip().replace('%', '', 1).strip()
                if small:
                    quantity = text(small).strip().replace('qty', '').replace(',', '').strip()
            rows.append({**base, 'Person': text(td(0)).strip(), 'Date': norm_date_trades(_date_cell(td(1))),
                         'Type': type_short, 'Type Detail': type_detail,
                         'Percent': percent, 'Quantity': quantity})
        else:
            person = person_link = ''
            if td(0) is not None:
                a = td(0).find('a')
                if a:
                    person = text(a).strip()
                    if a.get('href'):
                        person_link = urljoin(BASE + '/', a.get('href'))
                else:
                    person = text(td(0)).strip()
            typ = text(td(2).select_one('span.sub') or td(2)).strip() if td(2) is not None else ''
            value_cr = quantity = price = ''
            if td(3) is not None:
                strong, small = td(3).find('strong'), td(3).find('small')
                if strong:
                    value_cr = text(strong).strip().replace(' crore', '', 1).replace(',', '')
                if small:
                    parts = text(small).strip().split('@')
                    if len(parts) == 2:
                        quantity = parts[0].strip().replace(',', '')
                        price = parts[1].strip()
            rows.append({**base, 'Person': person, 'Person Link': person_link,
                         'Date': norm_date_trades(_date_cell(td(1))), 'Type': typ,
                         'Value (Cr)': value_cr, 'Quantity': quantity, 'Price': price})
    return rows, len(trs) == 0


def extract_insider_trades(soup: BeautifulSoup, kind=None):
    trs = _trade_rows(soup)
    rows = []
    for tr in trs:
        base = _trade_base(tr)
        if base is None:
            continue
        tds = tr.find_all('td')
        td = lambda i: tds[i] if len(tds) > i else None   # noqa: E731

        person = role = ''
        if td(0) is not None:
            clone = copy.copy(td(0))
            small = clone.select_one('small.sub')
            role = text(small).strip() if small else ''
            if small:
                small.decompose()
            person = text(clone).strip()

        type_str = shares = ''
        type_div = td(2).select_one('div.sub') if td(2) is not None else None
        if type_div:
            bold = type_div.select_one('span.font-weight-500')
            type_str = text(bold).strip() if bold else ''
            shares = text(type_div).replace(type_str, '', 1).replace('shares', '', 1).replace(',', '').strip()
        else:
            type_str = text(td(2)).strip()

        strong = td(3).find('strong') if td(3) is not None else None
        value = text(strong).strip().replace(' lacs', '', 1).replace(',', '') if strong else ''

        rows.append({'Company': base['Company'], 'Company Link': base['Company Link'], 'Ticker': base['Ticker'],
                     'Person': person, 'Person Role': role, 'Date': norm_date_insider(_date_cell(td(1))),
                     'Type': type_str, 'Shares': shares, 'Value (Lacs)': value})
    return rows, len(trs) == 0


def extract_news(soup: BeautifulSoup):
    rows = []
    for card in soup.select('div.card.card-medium'):
        date_el = card.select_one('.sub.margin-bottom-16')
        if not date_el:
            continue
        date_norm = norm_date_news(text(date_el))
        for item in card.select('.announcement-item'):
            company_url = ticker = ann_url = title = summary = ''
            comp_a = item.select_one('a.sub-link')
            if comp_a:
                company_url = comp_a.get('href') or ''
                if company_url.startswith('/'):
                    company_url = BASE + company_url
                ticker = ticker_from_href(company_url)
            ann_a = item.select_one('a[href*="bseindia.com"], a[href*="nsearchives"]')
            if ann_a:
                ann_url = ann_a.get('href') or ''
                parts = []
                for child in ann_a.children:
                    if isinstance(child, NavigableString) and not isinstance(child, Comment):
                        t = str(child).strip()
                        if t:
                            parts.append(t)
                    elif isinstance(child, Tag) and child.name == 'div' and 'sub' in (child.get('class') or []):
                        summary = text(child).strip()
                title = ' '.join(parts).strip()
            if ticker or title:
                rows.append({'date': date_norm, 'ticker': ticker, 'company_url': company_url,
                             'title': title, 'summary': summary, 'announcement_url': ann_url})

    next_qs = None
    btn = soup.select_one('button[onclick*="ajaxLoad"]')
    if btn:
        m = re.search(r"ajaxLoad\(event,\s*'(\?ts=[^']+)'", btn.get('onclick') or '')
        if m:
            next_qs = m.group(1)
    return rows, len(rows) == 0, next_qs


def extract_mw4me(soup: BeautifulSoup):
    """MoneyWorks4Me company news (extractors.js extractMoneyWorksPage)."""
    items = []
    for sel in ('#main-company-content ul.news-list > li', '#main-company-content li.newswise-conatiner',
                '#main-company-content ul > li', 'ul.news-list > li', 'li.newswise-conatiner'):
        items = soup.select(sel)
        if items:
            break
    rows = []
    for li in items:
        link_el = li.select_one('a.news-headline') or li.select_one('a[href*="/company/news/"]')
        if not link_el:
            continue
        headline = re.sub(r'\s+', ' ', text(link_el)).strip()
        link = link_el.get('href') or ''
        if link and not re.match(r'^https?:', link, re.I):
            link = urljoin(MW4ME + '/', link)
        date_el = li.select_one('.news-date') or li.select_one('.text-black-75.fw-medium')
        date = re.sub(r'\s+', ' ', text(date_el)).strip() if date_el else ''
        if not date:
            m = re.search(r'\b(\d{1,2}[-/]\d{1,2}[-/]\d{2,4})\b', text(li))
            if m:
                date = m.group(1)
        if date and headline:
            rows.append({'Date': date, 'Headline': headline, 'Link': link})
    return rows, len(rows) == 0


# ── Layout checks: refuse to save rows that no longer look right ───────────

_TRADE_DATE = re.compile(r'^\d{1,2}-[A-Za-z]{3}-\d{4}$')
_ANY_DATE = object()          # check_layout: any date _canon_date understands
_ISO_DATE = re.compile(r'^\d{4}-\d{2}-\d{2}$')


def check_layout(source: str, rows: list[dict], field: str, pattern=None, min_share=0.6):
    """At least min_share of a page's rows must have `field` filled (and
    matching `pattern`). Otherwise the parser is reading the wrong thing."""
    if not rows:
        return
    def fits(v):
        if pattern is None:
            return True
        if pattern is _ANY_DATE:
            return _canon_date(v) is not None
        return bool(pattern.match(v))
    good = sum(1 for r in rows if (r.get(field) or '').strip() and fits(r[field].strip()))
    if good / len(rows) < min_share:
        sample = json.dumps(rows[0], ensure_ascii=False)[:300]
        raise LayoutError(f'{source}: only {good}/{len(rows)} rows have a valid "{field}" — '
                          f'screener.in may have changed its page layout. First row: {sample}')


# ── screener.in client ─────────────────────────────────────────────────────

class Screener:
    needs_login = True
    name = 'screener.in'

    def __init__(self, username: str, password: str, save_html: str | None = None):
        self._username, self._password = username, password
        self.save_html = save_html
        self.s = requests.Session()
        self.s.headers.update({
            'User-Agent': UA,
            'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
            'Accept-Language': 'en-IN,en-GB;q=0.9,en;q=0.8',
        })
        self._last_request = 0.0
        self._delay = PAGE_DELAY
        self._referer = BASE + '/'
        self.pages_fetched = 0

    # pacing ─ a person reading pages, not a crawler
    def set_pace(self, delay):
        self._delay = delay

    def _wait_turn(self):
        if self._last_request:
            target = self._last_request + random.uniform(*self._delay)
            pause = target - time.monotonic()
            if pause > 0:
                time.sleep(pause)

    def pause_between_sources(self):
        if self._last_request:
            time.sleep(random.uniform(*BETWEEN_SOURCES))

    @staticmethod
    def _why(r) -> str:
        """', server X: <first words of the page>' — to tell a firewall from a bug."""
        headers = getattr(r, 'headers', None) or {}
        server = headers.get('Server') or headers.get('server') or ''
        body = re.sub(r'<[^>]+>', ' ', (getattr(r, 'text', '') or '')[:2000])
        body = re.sub(r'\s+', ' ', body).strip()[:140]
        extra = [f'server {server}'] if server else []
        for h in ('x-cache', 'x-amz-cf-pop', 'cf-ray'):
            if headers.get(h):
                extra.append(f'{h} {headers.get(h)}')
        if body:
            extra.append(f'"{body}"')
        return (', ' + ', '.join(extra)) if extra else ''

    @staticmethod
    def _is_challenge(r: requests.Response) -> bool:
        head = r.text[:4000] if r.text else ''
        return ('Just a moment' in head or 'cf-chl' in head or 'Attention Required' in head
                or 'Verify you are human' in head or 'Sucuri WebSite Firewall' in head
                or 'Access Denied - Sucuri' in head)

    def _on_auth_page(self, r: requests.Response) -> bool:
        if not self.needs_login:
            return False
        path = urlparse(r.url).path
        return path.startswith('/login') or path.startswith('/register')

    def login(self):
        log('🔐 Logging in to screener.in…')
        try:
            r = self.s.get(BASE + '/login/', timeout=(15, 45))
        except requests.RequestException as e:
            raise LoginError(f'could not reach screener.in: {type(e).__name__}') from None
        self._last_request = time.monotonic()
        if r.status_code in (403, 429) or self._is_challenge(r):
            raise BlockedError(f'screener.in refused the login page (HTTP {r.status_code})')
        if r.status_code != 200:
            raise LoginError(f'login page returned HTTP {r.status_code}')
        soup = BeautifulSoup(r.text, 'html.parser')
        csrf = soup.select_one('input[name="csrfmiddlewaretoken"]')
        if not csrf or not csrf.get('value'):
            raise LoginError('login page has no CSRF token — the login form changed')

        time.sleep(random.uniform(2.0, 4.0))      # someone typing
        try:
            r = self.s.post(BASE + '/login/', data={
                'csrfmiddlewaretoken': csrf['value'], 'next': '',
                'username': self._username, 'password': self._password,
            }, headers={'Referer': BASE + '/login/', 'Origin': BASE}, timeout=(15, 45))
        except requests.RequestException as e:
            raise LoginError(f'login request failed: {type(e).__name__}') from None
        self._last_request = time.monotonic()
        if r.status_code in (403, 429) or self._is_challenge(r):
            raise BlockedError(f'screener.in refused the login (HTTP {r.status_code})')
        page = BeautifulSoup(r.text, 'html.parser')
        still_on_form = self._on_auth_page(r) or page.select_one('input[name="password"]') is not None
        if still_on_form:
            raise LoginError('screener.in did not accept the login. ' + self._login_diagnosis(r, page))
        log('   ✓ logged in')

    def _login_diagnosis(self, r, page) -> str:
        """What screener.in said, with the email masked. Never the password."""
        said = []
        for el in page.select('.errorlist, .errornote, .form-error, .error, .alert, .messages, '
                              '[class*="error"], [role="alert"]'):
            t = re.sub(r'\s+', ' ', el.get_text(' ')).strip()
            if t and t not in said:
                said.append(t)
        msg = ' | '.join(said)[:300]
        if self._username:
            msg = msg.replace(self._username, '<your email>')
        if self._password and self._password in msg:
            msg = '(message hidden)'
        body = r.text.lower()
        hint = []
        if any(k in body for k in ('otp', 'verification code', 'verify your', 'captcha')):
            hint.append('screener.in asked for an extra check (OTP / verification / captcha) — it does not '
                        'trust logins from GitHub servers')
        hint.append(f'HTTP {r.status_code} at {urlparse(r.url).path}')
        if self._password != self._password.strip():
            hint.append('the password secret starts or ends with a space — re-paste it without spaces')
        return (f'screener.in says: "{msg}". ' if msg else 'screener.in gave no error text. ') + \
            '; '.join(hint) + '. Check SCREENER_USERNAME / SCREENER_PASSWORD (an account that only uses ' \
            '"Continue with Google" has no password — set one on screener.in first).'

    def get(self, url: str, save_as: str | None = None, as_json: bool = False, headers: dict | None = None,
            as_text: bool = False):
        """One page, with retries for network errors / 5xx, one re-login if the
        session drops, and an immediate stop if we're being refused."""
        relogged = False
        attempt = 0
        while True:
            attempt += 1
            self._wait_turn()
            try:
                r = self.s.get(url, timeout=(15, 60), headers={'Referer': self._referer, **(headers or {})})
                err = None
            except requests.RequestException as e:
                r, err = None, e
            self._last_request = time.monotonic()

            if r is None:
                if attempt >= 4:
                    raise SourceError(f'{url}: network error after {attempt} tries ({type(err).__name__})')
                wait = 5 * 2 ** (attempt - 1)
                warn(f'network error ({type(err).__name__}) — retry {attempt}/3 in {wait}s')
                time.sleep(wait)
                continue

            if r.status_code == 429:
                after = r.headers.get('Retry-After', '')
                wait = min(int(after), 300) if after.isdigit() else 60 * attempt
                if attempt >= 3:
                    raise BlockedError(f'{self.name} rate-limited us (HTTP 429) {attempt} times')
                warn(f'HTTP 429 (slow down) — waiting {wait}s')
                time.sleep(wait)
                continue
            if r.status_code in (403, 405) or self._is_challenge(r):
                raise BlockedError(f'{self.name} refused {url} (HTTP {r.status_code}{self._why(r)}) — stopping so '
                               f'we are not flagged')
            if r.status_code >= 500:
                if attempt >= 4:
                    raise SourceError(f'{url}: HTTP {r.status_code} after {attempt} tries')
                wait = 10 * 2 ** (attempt - 1)
                warn(f'HTTP {r.status_code} — retry {attempt}/3 in {wait}s')
                time.sleep(wait)
                continue
            if self._on_auth_page(r):
                if relogged:
                    raise LoginError('screener.in logged us out again right after logging in')
                warn('session expired — logging in again')
                self.login()
                relogged = True
                attempt = 0
                continue
            if r.status_code != 200:
                raise SourceError(f'{url}: HTTP {r.status_code}{self._why(r)}')

            self.pages_fetched += 1
            self._referer = url
            if self.save_html and save_as:
                os.makedirs(self.save_html, exist_ok=True)
                with open(os.path.join(self.save_html, save_as), 'w', encoding='utf-8') as f:
                    f.write(r.text)
            if as_text:
                if 'charset' not in str((getattr(r, 'headers', None) or {}).get('Content-Type', '')).lower():
                    try:
                        r.encoding = 'utf-8'      # NSE sends text/csv without a charset
                    except AttributeError:
                        pass
                return r.text.lstrip('\ufeff')
            if as_json:
                try:
                    return r.json()
                except ValueError:
                    raise LayoutError(f'{url}: expected JSON, got {r.headers.get("Content-Type", "?")}') from None
            soup = BeautifulSoup(r.text, 'html5lib')
            if self.needs_login and soup.select_one('input[name="password"]') \
                    and soup.select_one('input[name="csrfmiddlewaretoken"]'):
                raise LoginError('screener.in showed a login form instead of data')
            return soup


class MoneyWorks4Me(Screener):
    """Public pages, no login. Same pacing, retries and block handling."""
    needs_login = False
    name = 'moneyworks4me.com'

    def __init__(self, save_html: str | None = None):
        super().__init__('', '', save_html)
        self._referer = MW4ME + '/'

    def login(self):
        pass


class Trendlyne(Screener):
    """Public JSON the market-insights page itself loads. No login."""
    needs_login = False
    name = 'trendlyne.com'

    def __init__(self, save_html: str | None = None):
        super().__init__('', '', save_html)
        self._referer = TRENDLYNE + '/market-insights/'

    def login(self):
        pass


class NSE(Screener):
    """NSE surveillance CSVs. No login."""
    needs_login = False
    name = 'nseindia'

    def __init__(self, save_html: str | None = None):
        super().__init__('', '', save_html)
        self._referer = 'https://www.nseindia.in/'

    def login(self):
        pass


# ── Parquet I/O ────────────────────────────────────────────────────────────

def read_parquet(path: str):
    """→ (columns, records) with every value a string ('' for null), the way
    the extension's github-sink reads it."""
    if not os.path.exists(path):
        return [], []
    table = pq.read_table(path)
    columns = table.column_names
    records = []
    for row in table.to_pylist():
        records.append({c: ('' if row.get(c) is None else str(row.get(c))) for c in columns})
    return columns, records


def write_parquet(path: str, columns: list[str], records: list[dict]) -> None:
    """All-string columns (same as the extension). Temp file → read back and
    check → atomic swap, so a crash never leaves a broken file."""
    arrays = [pa.array([('' if r.get(c) is None else str(r.get(c))) for r in records], type=pa.string())
              for c in columns]
    table = pa.Table.from_arrays(arrays, names=columns)
    folder = os.path.dirname(os.path.abspath(path))
    fd, tmp = tempfile.mkstemp(suffix='.parquet.tmp', dir=folder)
    os.close(fd)
    try:
        pq.write_table(table, tmp, compression='snappy')
        check = pq.read_metadata(tmp)
        if check.num_rows != len(records) or pq.read_schema(tmp).names != columns:
            raise RuntimeError(f'{path}: read-back check failed '
                               f'({check.num_rows} rows written, {len(records)} expected)')
        if os.path.getsize(tmp) > 95 * 1024 * 1024:
            raise RuntimeError(f'{path} would exceed 95 MB — GitHub rejects files over 100 MB')
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)


def remap(columns: list[str], records: list[dict], expected: list[str]) -> list[dict]:
    """Re-key positionally onto `expected`, like github-sink getAll()."""
    return [{k: (r.get(columns[i], '') if i < len(columns) else '') for i, k in enumerate(expected)}
            for r in records]


# ── Once-a-day state ───────────────────────────────────────────────────────

STATE_FILE = 'screener_sync_state.json'


def load_state(data_dir: str) -> dict:
    path = os.path.join(data_dir, STATE_FILE)
    try:
        with open(path, encoding='utf-8') as f:
            data = json.load(f)
        return data if isinstance(data, dict) else {}
    except FileNotFoundError:
        return {}
    except (ValueError, OSError) as e:
        warn(f'{STATE_FILE} unreadable ({type(e).__name__}) — treating every source as not done today')
        return {}


def save_state(data_dir: str, updates: dict) -> None:
    """Merge per-source entries into the state file (atomic write)."""
    if not updates:
        return
    state = load_state(data_dir)
    state.update(updates)
    path = os.path.join(data_dir, STATE_FILE)
    tmp = path + '.tmp'
    with open(tmp, 'w', encoding='utf-8', newline='\n') as f:
        json.dump(state, f, ensure_ascii=False, indent=1, sort_keys=True)
        f.write('\n')
    os.replace(tmp, path)


def done_today(state: dict, sid: str) -> str | None:
    """'HH:MM' if this source already finished today (IST), else None."""
    e = state.get(sid) or {}
    return e.get('time') if e.get('date') == ist_today().strftime('%Y-%m-%d') else None


def state_updates(report: dict, results: dict, sheets_given: bool) -> dict:
    """Sources whose every target was written (or had nothing new) this run."""
    now = ist_today()
    out = {}
    for plan in report['plans']:
        sid, r = plan['source'], results.get(plan['source'], {})
        gh = r.get('github')
        if not gh or gh['msg'].startswith('WRITE FAILED'):
            continue
        if sheets_given:
            if report.get('sheets_off') or sid in report['sheets_failed']:
                continue
            gs = r.get('sheets')
            if 'sheets' in plan['targets'] and (not gs or gs['msg'].startswith('WRITE FAILED')):
                continue
        out[sid] = {'date': now.strftime('%Y-%m-%d'), 'time': now.strftime('%H:%M'),
                    'github_added': gh['added'] if gh['written'] else 0,
                    'sheets_added': (r['sheets']['added'] if r.get('sheets', {}).get('written') else 0)
                    if 'sheets' in r else None}
    return out


def trendlyne_key(r: dict) -> str:
    """The extension's identity for an insight: tag || text || url."""
    return f"{r.get('tag', '')}||{r.get('market_insight', '')}||{r.get('insight_url', '')}"


# ── Sources ────────────────────────────────────────────────────────────────

TRADE_COLS = ['Company', 'Ticker', 'Company Link', 'Person', 'Person Link', 'Date', 'Type',
              'Value (Cr)', 'Quantity', 'Price']
TRADE_FP = ['Company', 'Person', 'Date', 'Type', 'Value (Cr)', 'Quantity', 'Price']

SOURCES = {
    'latestResults': {'aliases': ['results'], 'file': 'Results.parquet', 'kind': 'results', 'max_pages': 60},
    'upcomingResults': {'aliases': ['upcoming'], 'file': 'Upcoming_Result.parquet', 'kind': 'upcoming',
                        'max_pages': 40},
    'bulkTrades': {'aliases': ['bulk'], 'file': 'BulkTrades.parquet', 'kind': 'trades', 'max_pages': 40,
                   'url': BASE + '/trades/bulk/?o=-2&p={p}', 'columns': TRADE_COLS, 'fp': TRADE_FP,
                   'extract': lambda s: extract_trade_table(s, 'bulk')},
    'blockTrades': {'aliases': ['block'], 'file': 'BlockTrades.parquet', 'kind': 'trades', 'max_pages': 40,
                    'url': BASE + '/trades/block/?o=-2&p={p}', 'columns': TRADE_COLS, 'fp': TRADE_FP,
                    'extract': lambda s: extract_trade_table(s, 'block')},
    'sastTrades': {'aliases': ['sast'], 'file': 'SastTrades.parquet', 'kind': 'trades', 'max_pages': 40,
                   'url': BASE + '/trades/sast/?o=-2&p={p}',
                   'columns': ['Company', 'Ticker', 'Company Link', 'Person', 'Date', 'Type', 'Type Detail',
                               'Percent', 'Quantity'],
                   'fp': ['Company', 'Person', 'Date', 'Type', 'Type Detail', 'Percent', 'Quantity'],
                   'extract': lambda s: extract_trade_table(s, 'sast')},
    'insiderTrades': {'aliases': ['insider', 'insiders'], 'file': 'InsiderTrades.parquet', 'kind': 'trades',
                      'max_pages': 40, 'url': BASE + '/trades/insiders/?o=-2&p={p}',
                      'columns': ['Company', 'Ticker', 'Company Link', 'Person', 'Person Role', 'Date', 'Type',
                                  'Shares', 'Value (Lacs)'],
                      'fp': ['Company', 'Person', 'Date', 'Type', 'Shares'],
                      'extract': extract_insider_trades},
    'news': {'aliases': ['announcements'], 'file': 'NSE_news.parquet', 'kind': 'news', 'max_pages': 60,
             'key': 'announcement_url'},
    'mw4meNews': {'aliases': ['mw4me', 'moneyworks'], 'file': 'news.parquet', 'kind': 'mw4me', 'max_pages': 10,
                  'site': 'mw4me', 'key': 'Link'},
    # max_pages = how many days back to look (one request per day)
    'trendlyneNews': {'aliases': ['trendlyne', 'insights'], 'file': 'insights.parquet', 'kind': 'trendlyne',
                      'max_pages': 10, 'site': 'trendlyne', 'key': trendlyne_key,
                      # Trendlyne answers HTTP 405 to GitHub's servers (works from home):
                      # not in "all"; run it by name where it is allowed.
                      'default': False},
    'surveillance': {'aliases': ['nse', 'sm', 'asm'], 'file': 'SURVEILLANCE.parquet', 'kind': 'surveillance',
                     'max_pages': 1, 'site': 'nse'},
    # No website: copies new rows of insights.parquet (written by the extension)
    # to the TrendlyneNews sheet.
    'trendlyneSheet': {'aliases': ['trendlynesheet'], 'file': 'insights.parquet', 'kind': 'mirror',
                       'max_pages': 1, 'site': 'local', 'key': trendlyne_key},
}

RESULTS_FINAL = ['S.No.', 'Company', 'Ticker', 'Link', 'Price (Rs)', 'M.Cap (Cr)', 'P/E',
                 'Qtr Name (Current)', 'Qtr Name (Previous)', 'Qtr Name (YoY)',
                 'Sales (Current)', 'Sales (Previous)', 'Sales (YoY Qtr)',
                 'EBIDT (Current)', 'EBIDT (Previous)', 'EBIDT (YoY Qtr)',
                 'Net Profit (Current)', 'Net Profit (Previous)', 'Net Profit (YoY Qtr)',
                 'EPS (Current)', 'EPS (Previous)', 'EPS (YoY Qtr)']
RESULTS_MATCH = [c for c in RESULTS_FINAL if c not in ('S.No.', 'Price (Rs)', 'M.Cap (Cr)', 'P/E')]
RESULTS_STOP = ['Company', 'Qtr Name (Current)', 'Qtr Name (Previous)', 'Qtr Name (YoY)']
UPCOMING_COLS = ['Company', 'Ticker', 'Link', 'Result Date']
NEWS_COLS = ['date', 'ticker', 'company_url', 'title', 'summary', 'announcement_url']
MW4ME_COLS = ['Date', 'Headline', 'Link']
TRENDLYNE_COLS = ['timestamp', 'ticker', 'tag', 'market_insight', 'insight_url']
SURV_COLS = ['Ticker', 'ASM STAGE', 'ESM STAGE', 'GSM STAGE', 'SME']
_TL_TS = re.compile(r'^\d{4}-\d{2}-\d{2} \d{2}:\d{2}:00$')

_MW4ME_DATE = re.compile(r'^\d{1,2}[-/]\d{1,2}[-/]\d{2,4}$')


def resolve_sources(spec: str) -> list[str]:
    if not spec or spec.strip().lower() == 'all':
        return [s for s, c in SOURCES.items() if c.get('default', True)]
    lookup = {}
    for sid, cfg in SOURCES.items():
        lookup[sid.lower()] = sid
        for a in cfg['aliases']:
            lookup[a] = sid
    out = []
    for part in re.split(r'[,\s]+', spec.strip()):
        if not part:
            continue
        sid = lookup.get(part.lower())
        if not sid:
            error(f'Unknown source "{part}". Use: all, ' +
                  ', '.join(f'{s} ({"/".join(c["aliases"])})' for s, c in SOURCES.items()))
            raise SystemExit(2)
        if sid not in out:
            out.append(sid)
    return [s for s in SOURCES if s in out]          # keep the extension's order


def source_columns(sid: str) -> list[str]:
    kind = SOURCES[sid]['kind']
    if kind == 'trades':
        return ['S.No.'] + SOURCES[sid]['columns']
    return {'results': RESULTS_FINAL, 'upcoming': UPCOMING_COLS, 'news': NEWS_COLS,
            'mw4me': MW4ME_COLS, 'trendlyne': TRENDLYNE_COLS, 'surveillance': SURV_COLS,
            'mirror': TRENDLYNE_COLS}[kind]


# ── Google Sheets (the extension's second target) ──────────────────────────
# Same spreadsheets and tabs as the extension's defaults (sync/config.js).
# Each spreadsheet must be shared (Editor) with the service account's
# client_email. A spreadsheet id is not a password: only accounts the sheet
# is shared with can open it.

SHEETS = {
    'latestResults': ('17tU7IR4AA0jfWYSdK1WlYnzr4NKb3VtIu8_Rc4r2nQU', 'LatestResult'),
    'upcomingResults': ('1hfwZ86aU3HgOaJzXkW3q0QE2bebPsvUJP0aaq0MTE0c', 'U_Result'),
    'bulkTrades': ('1FUxxA-RfttyXJD4xk6Oq12jkuaybGM46uDjqOEMZK6A', 'BulkTrades'),
    'blockTrades': ('1FUxxA-RfttyXJD4xk6Oq12jkuaybGM46uDjqOEMZK6A', 'BlockTrades'),
    'sastTrades': ('1FUxxA-RfttyXJD4xk6Oq12jkuaybGM46uDjqOEMZK6A', 'SastTrades'),
    'insiderTrades': ('1FUxxA-RfttyXJD4xk6Oq12jkuaybGM46uDjqOEMZK6A', 'InsiderTrades'),
    'news': ('17PiFFcOOM-DorU6ETTOgykUgkFWhlyg5l690HRveaLs', 'SC_news'),
    'mw4meNews': ('17tU7IR4AA0jfWYSdK1WlYnzr4NKb3VtIu8_Rc4r2nQU', 'MoneyWork4Me'),
    'trendlyneNews': ('17tU7IR4AA0jfWYSdK1WlYnzr4NKb3VtIu8_Rc4r2nQU', 'TrendlyneNews'),
    'surveillance': ('1rlG9c8byneWs9kDbDdKv-NSRHzOMXQYED5xkNcQijVU', 'SM'),
    'trendlyneSheet': ('17tU7IR4AA0jfWYSdK1WlYnzr4NKb3VtIu8_Rc4r2nQU', 'TrendlyneNews'),
}
LABEL = {'github': 'GH', 'sheets': 'GS'}


class SheetsError(Exception):
    """A Google Sheets problem: only the Sheets side of that source fails."""


def _col_letter(n: int) -> str:
    s = ''
    while n > 0:
        n, rem = divmod(n - 1, 26)
        s = chr(65 + rem) + s
    return s or 'A'


def _a1(tab: str, rng: str = '') -> str:
    q = "'" + tab.replace("'", "''") + "'"
    return f'{q}!{rng}' if rng else q


class Sheets:
    API = 'https://sheets.googleapis.com/v4/spreadsheets'

    def __init__(self, creds_json: str):
        from google.auth.transport.requests import AuthorizedSession
        from google.oauth2 import service_account
        try:
            info = json.loads(creds_json)
        except ValueError:
            raise SheetsError('GOOGLE_CREDENTIALS is not valid JSON — paste the WHOLE creds.json file, '
                              'including the { and }') from None
        if not isinstance(info, dict) or not info.get('client_email') or not info.get('private_key'):
            raise SheetsError('GOOGLE_CREDENTIALS is not a service-account key (needs client_email and private_key)')
        try:
            creds = service_account.Credentials.from_service_account_info(
                info, scopes=['https://www.googleapis.com/auth/spreadsheets'])
        except Exception as e:                 # noqa: BLE001 — never echo the key
            raise SheetsError(f'GOOGLE_CREDENTIALS could not be loaded ({type(e).__name__})') from None
        self.client_email = info['client_email']
        self.s = AuthorizedSession(creds)
        self._props = {}

    def _call(self, method: str, url: str, what: str, **kw):
        from google.auth.exceptions import GoogleAuthError
        for attempt in range(1, 6):
            try:
                r = self.s.request(method, url, timeout=180, **kw)
            except GoogleAuthError as e:
                raise SheetsError(f'Google refused the service-account key: {str(e)[:200]}') from None
            except requests.RequestException as e:
                if attempt == 5:
                    raise SheetsError(f'{what}: network error ({type(e).__name__})') from None
                time.sleep(3 * 2 ** attempt)
                continue
            if r.status_code == 429 or r.status_code >= 500:
                if attempt == 5:
                    raise SheetsError(f'{what}: HTTP {r.status_code} after 5 tries')
                time.sleep(5 * 2 ** attempt)
                continue
            if r.ok:
                return r.json() if r.content else {}
            try:
                msg = r.json().get('error', {}).get('message', '')
            except ValueError:
                msg = r.text[:200]
            if r.status_code == 403:
                msg += f' — share the spreadsheet with {self.client_email} as Editor'
            raise SheetsError(f'{what}: HTTP {r.status_code} {msg[:300]}')

    def _tab(self, sheet_id: str, tab: str, fresh: bool = False) -> dict:
        if fresh or sheet_id not in self._props:
            meta = self._call('GET', f'{self.API}/{sheet_id}?fields=sheets.properties', 'read spreadsheet info')
            self._props[sheet_id] = {s['properties']['title']: s['properties'] for s in meta.get('sheets', [])}
        props = self._props[sheet_id].get(tab)
        if not props:
            raise SheetsError(f'tab "{tab}" not found in spreadsheet {sheet_id[:10]}…')
        return props

    def records(self, sheet_id: str, tab: str, columns: list[str], top: int | None = None) -> list[dict]:
        """Data rows (header skipped), keyed positionally onto `columns`."""
        self._tab(sheet_id, tab)
        rng = _a1(tab, f'A1:{_col_letter(len(columns))}{top + 1}') if top else _a1(tab)
        data = self._call('GET', f'{self.API}/{sheet_id}/values/{requests.utils.quote(rng, safe="")}',
                          f'read {tab}')
        vals = data.get('values', [])
        return [{c: (str(row[i]) if i < len(row) else '') for i, c in enumerate(columns)} for row in vals[1:]]

    def prepend(self, sheet_id: str, tab: str, arrays: list[list]) -> None:
        """Insert rows under the header, leaving everything else in place. If
        the values can't be written, the empty rows are removed again."""
        gid = self._tab(sheet_id, tab)['sheetId']
        rng = {'sheetId': gid, 'dimension': 'ROWS', 'startIndex': 1, 'endIndex': 1 + len(arrays)}
        self._call('POST', f'{self.API}/{sheet_id}:batchUpdate', f'insert rows in {tab}',
                   json={'requests': [{'insertDimension': {'range': rng, 'inheritFromBefore': False}}]})
        try:
            self._call('PUT', f'{self.API}/{sheet_id}/values/{requests.utils.quote(_a1(tab, "A2"), safe="")}'
                              '?valueInputOption=USER_ENTERED', f'write rows to {tab}',
                       json={'values': arrays})
        except SheetsError:
            try:
                self._call('POST', f'{self.API}/{sheet_id}:batchUpdate', f'undo inserted rows in {tab}',
                           json={'requests': [{'deleteDimension': {'range': rng}}]})
            except SheetsError as e2:
                warn(f'{tab}: could not remove {len(arrays)} blank rows after a failed write: {e2}')
            raise

    def rewrite(self, sheet_id: str, tab: str, header: list[str], arrays: list[list]) -> None:
        """Write the new table over the old one first, then clear what is left
        below it — the sheet is never empty, even if a call fails."""
        self._tab(sheet_id, tab)
        self._call('PUT', f'{self.API}/{sheet_id}/values/{requests.utils.quote(_a1(tab, "A1"), safe="")}'
                          '?valueInputOption=USER_ENTERED', f'write {tab}',
                   json={'values': [header] + arrays})
        rows = self._tab(sheet_id, tab, fresh=True)['gridProperties']['rowCount']
        first_left = len(arrays) + 2
        if rows >= first_left:
            self._call('POST', f'{self.API}/{sheet_id}/values/'
                               f'{requests.utils.quote(_a1(tab, f"{first_left}:{rows}"), safe="")}:clear',
                       f'clear old rows in {tab}', json={})


# ── Scraping: one pass over the pages, one depth per target ────────────────
# Like the extension: every target (GitHub parquet, Google Sheet) keeps its own
# "where am I up to"; pages are read until every target is caught up, and each
# gets exactly the rows that are new for it.

def _all_stopped(states):
    return all(st['stopped'] for st in states)


def _plan(sid, mode, pages, states, extra=None):
    cols = source_columns(sid)
    plan = {'source': sid, 'file': SOURCES[sid]['file'], 'mode': mode, 'columns': cols, 'pages': pages,
            'targets': {}}
    for st in states:
        t = {'rows': [{c: r.get(c, '') for c in cols} for r in st['new']], 'caught_up': st['stopped']}
        if 'updated' in st:
            t['rows'] += [{c: r.get(c, '') for c in cols} for r in st['updated']]
            t['note'] = f'{len(st["new"])} new, {len(st["updated"])} updated'
        if extra and st['name'] in extra:
            t.update(extra[st['name']])
        plan['targets'][st['name']] = t
    return plan


def _end_of_list(states):
    for st in states:
        st['stopped'] = True


def _progress(page, n_rows, states):
    log(f'   page {page}: {n_rows} rows · ' + ' · '.join(
        f'[{LABEL[s["name"]]}] +{len(s["new"]) + len(s.get("updated", []))}' + (' ✓' if s['stopped'] else '')
        for s in states))


def scrape_trades(sc, sid: str, targets: list[dict], max_pages: int):
    cfg = SOURCES[sid]
    states = [{'name': t['name'], 'fps': {fingerprint(r, cfg['fp']) for r in t['records']},
               'run': 0, 'new': [], 'stopped': False} for t in targets]
    page = 0
    for page in range(1, max_pages + 1):
        soup = sc.get(cfg['url'].format(p=page), save_as=f'{sid}-p{page}.html')
        rows, empty = cfg['extract'](soup)
        if empty or not rows:
            if page == 1:
                raise LayoutError(f'{sid}: page 1 has no rows — layout changed or not logged in')
            _end_of_list(states)
            break
        check_layout(sid, rows, 'Date', _ANY_DATE)
        check_layout(sid, rows, 'Company')
        for row in rows:
            if is_invalid_ticker(row.get('Ticker')):
                continue
            fp = fingerprint(row, cfg['fp'])
            for st in states:
                if st['stopped']:
                    continue
                if fp in st['fps']:
                    st['run'] += 1
                    if st['run'] >= 3:
                        st['stopped'] = True
                else:
                    st['run'] = 0
                    st['new'].append(row)
                    st['fps'].add(fp)
            if _all_stopped(states):
                break
        _progress(page, len(rows), states)
        if _all_stopped(states):
            break
    return _plan(sid, 'prepend', page, states)


def scrape_results(sc, sid: str, targets: list[dict], max_pages: int):
    states = []
    for t in targets:
        fps = {}
        for r in t['records']:
            k = r['Ticker'].strip()
            if k:
                fps[k] = fingerprint(r, RESULTS_MATCH)
        states.append({'name': t['name'], 'fps': fps,
                       'markers': {fingerprint(r, RESULTS_STOP) for r in t['records'][:3]},
                       'matched': set(), 'seen': set(), 'new': [], 'updated': [], 'stopped': False})
    prev_key, page = None, 0
    for page in range(1, max_pages + 1):
        soup = sc.get(f'{BASE}/results/latest/?p={page}', save_as=f'{sid}-p{page}.html')
        rows, empty = extract_latest_results(soup)
        if empty or not rows:
            if page == 1:
                raise LayoutError(f'{sid}: page 1 has no results — layout changed or not logged in')
            _end_of_list(states)
            break
        key = json.dumps(rows, sort_keys=True)
        if key == prev_key:            # screener repeats the last page forever
            _end_of_list(states)
            break
        prev_key = key
        check_layout(sid, [r for r in rows if not is_invalid_ticker(r['Ticker'])], 'Qtr Name (Current)', None, 0.5)
        for row in rows:
            if is_invalid_ticker(row['Ticker']):
                continue
            stop_fp, cur_fp, ticker = fingerprint(row, RESULTS_STOP), fingerprint(row, RESULTS_MATCH), row['Ticker'].strip()
            for st in states:
                if st['stopped']:
                    continue
                if stop_fp in st['markers']:
                    st['matched'].add(stop_fp)
                if ticker not in st['seen']:
                    st['seen'].add(ticker)
                    if ticker in st['fps']:
                        if st['fps'][ticker] != cur_fp:
                            st['updated'].append(row)
                    else:
                        st['new'].append(row)
                if st['markers'] and len(st['matched']) == len(st['markers']):
                    st['stopped'] = True
            if _all_stopped(states):
                break
        _progress(page, len(rows), states)
        if _all_stopped(states):
            break
    # Results is a merge: the Sheets side needs the old sheet rows to merge into.
    extra = {t['name']: {'old': t['records']} for t in targets if t['name'] == 'sheets'}
    return _plan(sid, 'merge', page, states, extra)


def scrape_upcoming(sc, sid: str, targets: list[dict], max_pages: int):
    sc.set_pace(FAST_PAGE_DELAY)
    rows_all, prev_key, page, last_page = [], None, 0, None
    for page in range(1, max_pages + 1):
        soup = sc.get(f'{BASE}/upcoming-results/?p={page}', save_as=f'{sid}-p{page}.html')
        rows, empty = extract_upcoming_results(soup)
        if empty or not rows:
            break
        key = json.dumps(rows, sort_keys=True)
        if key == prev_key:
            break
        prev_key = key
        check_layout(sid, rows, 'Result Date', _ISO_DATE, 0.5)
        rows_all.extend(rows)
        last_page = upcoming_last_page(soup) or last_page
        log(f'   page {page}: {len(rows)} rows, {len(rows_all)} so far')
        if last_page is not None and page >= last_page:
            break
    else:
        if max_pages > 1:
            raise SourceError(f'{sid}: still more pages after {max_pages} — not rewriting a partial list '
                              f'(raise --max-pages)')
    seen, deduped = set(), []
    for r in rows_all:
        if is_invalid_ticker(r['Ticker']) or r['Ticker'] in seen:
            continue
        seen.add(r['Ticker'])
        deduped.append(r)
    states = [{'name': t['name'], 'new': deduped, 'stopped': True} for t in targets]
    return _plan(sid, 'rewrite', page, states)


def _scrape_feed(sc, sid, targets, max_pages, key, url_for, extract, date_field, date_re, skip_row=None):
    """Shared by announcements and MoneyWorks4Me: newest first, stop at a link
    that is already in the target's top rows."""
    states = [{'name': t['name'], 'stop': {r[key] for r in t['records'][:4] if r[key]},
               'seen': set(), 'new': [], 'stopped': False} for t in targets]
    nxt, prev_key, page = None, None, 0
    for page in range(1, max_pages + 1):
        url = url_for(page, nxt)
        if url is None:
            _end_of_list(states)
            break
        soup = sc.get(url, save_as=f'{sid}-p{page}.html')
        rows, empty, nxt = extract(soup)
        if empty or not rows:
            if page == 1:
                raise LayoutError(f'{sid}: page 1 has nothing — layout changed, blocked or not logged in')
            _end_of_list(states)
            break
        page_key = json.dumps(rows, sort_keys=True)
        if page_key == prev_key:
            _end_of_list(states)
            break
        prev_key = page_key
        check_layout(sid, rows, date_field, date_re)
        for row in rows:
            for st in states:
                if not st['stopped'] and row[key] and row[key] in st['stop']:
                    st['stopped'] = True
            if _all_stopped(states):
                break
            if skip_row and skip_row(row):
                continue
            for st in states:
                if st['stopped']:
                    continue
                if row[key]:
                    if row[key] in st['seen']:
                        continue
                    st['seen'].add(row[key])
                st['new'].append(row)
        _progress(page, len(rows), states)
        if _all_stopped(states):
            break
    return _plan(sid, 'prepend', page, states)


def scrape_news(sc, sid, targets, max_pages):
    def url_for(page, nxt):
        if page == 1:
            return f'{BASE}/announcements/'
        return f'{BASE}/announcements/{nxt}' if nxt else None     # no "load more": end of feed
    return _scrape_feed(sc, sid, targets, max_pages, 'announcement_url', url_for,
                        extract_news, 'date', _ANY_DATE, skip_row=lambda r: r['ticker'].isdigit())


def scrape_mw4me(sc, sid, targets, max_pages):
    def url_for(page, _nxt):
        return f'{MW4ME}/indianstocks/company-news' + (f'?page={page}' if page > 1 else '')

    def extract(soup):
        rows, empty = extract_mw4me(soup)
        return rows, empty, None
    return _scrape_feed(sc, sid, targets, max_pages, 'Link', url_for, extract, 'Date', _MW4ME_DATE)


def trendlyne_row(item: dict) -> dict:
    """One API item → the extension's insights.parquet row."""
    ts = re.sub(r'\s+', ' ', str(item.get('timeStamp') or '')).strip()
    m = re.search(r'(\d{1,2})\s+([A-Za-z]{3})[a-z]*,?\s+(\d{4})\s+(\d{1,2}):(\d{2})\s*(AM|PM)?', ts, re.I)
    timestamp = ''
    if m and m.group(2)[:3].lower() in _MONTHS:
        hh = int(m.group(4))
        if m.group(6):
            if m.group(6).upper() == 'PM' and hh < 12:
                hh += 12
            if m.group(6).upper() == 'AM' and hh == 12:
                hh = 0
        timestamp = (f'{m.group(3)}-{_MONTHS[m.group(2)[:3].lower()]}-{int(m.group(1)):02d} '
                     f'{hh:02d}:{m.group(5)}:00')
    url = str(item.get('url') or item.get('completeUrl') or '')
    mt = re.search(r'/(?:equity|stock|portfolio)/\d+/([^/]+)/', url, re.I)
    ticker = (mt.group(1) if mt else str(item.get('stockCode') or 'UNKNOWN')).upper()
    insight_url = str(item.get('screenRedirectUrl') or '')
    if insight_url.startswith('/'):
        insight_url = TRENDLYNE + insight_url
    return {'timestamp': timestamp, 'ticker': ticker, 'tag': str(item.get('label') or 'General').strip(),
            'market_insight': re.sub(r'\s+', ' ', str(item.get('notification') or '')).strip(),
            'insight_url': insight_url}


def scrape_trendlyne(sc, sid, targets, max_days):
    """Walk back one day at a time from today (IST), newest first, until every
    target reaches an insight it already has."""
    states = [{'name': t['name'], 'stop': {trendlyne_key(r) for r in t['records'][:4]},
               'seen': set(), 'new': [], 'stopped': False} for t in targets]
    today, i = ist_today(), 0
    # A browser opens the market-insights page first (it sets Trendlyne's cookies)
    # and the page then asks the API for the data, with the page as Referer.
    first_day = today.strftime('%Y-%m-%d')
    sc.get(f'{TRENDLYNE}/market-insights/?start_date={first_day}&end_date={first_day}', save_as=f'{sid}-page.html')
    csrf = sc.s.cookies.get('csrftoken')
    for i in range(max_days):
        day = (today - timedelta(days=i)).strftime('%Y-%m-%d')
        data = sc.get(f'{TRENDLYNE}/equity/api/market-insight/?start_date={day}&end_date={day}',
                      save_as=f'{sid}-{day}.json', as_json=True,
                      headers={'Accept': 'application/json, text/plain, */*', 'X-Requested-With': 'XMLHttpRequest',
                               **({'X-CSRFToken': csrf} if csrf else {})})
        body = data.get('body') if isinstance(data, dict) else None
        items = body.get('marketInsights') if isinstance(body, dict) else None
        if not isinstance(items, list):
            raise LayoutError(f'{sid}: Trendlyne answered without a marketInsights list — the API changed')
        rows = [trendlyne_row(it) for it in items if isinstance(it, dict)]
        check_layout(sid, rows, 'market_insight')
        check_layout(sid, rows, 'timestamp', _TL_TS)
        rows = sorted((r for r in rows if r['timestamp'].startswith(day)), key=lambda r: r['timestamp'], reverse=True)
        if len(items) >= 200 and (body.get('curtailMessage') or '') and len(rows) >= 200:
            warn(f'{sid}: Trendlyne capped {day} at 200 insights — some from that day may be missing')
        before = [len(st['new']) for st in states]
        for row in rows:
            k = trendlyne_key(row)
            for st in states:
                if not st['stopped'] and k in st['stop']:
                    st['stopped'] = True
            if _all_stopped(states):
                break
            for st in states:
                if st['stopped'] or k in st['seen']:
                    continue
                st['seen'].add(k)
                st['new'].append(row)
        log(f'   {day}: {len(rows)} insights · ' + ' · '.join(
            f'[{LABEL[st["name"]]}] +{len(st["new"]) - b}' + (' ✓' if st['stopped'] else '')
            for st, b in zip(states, before)))
        if _all_stopped(states):
            break
    return _plan(sid, 'prepend', i + 1, states)


def nse_csv(text: str) -> list[list[str]]:
    """CSV rows, cells trimmed; quoted cells may hold newlines (NSE's headers do)."""
    rows = []
    for row in csv.reader(io.StringIO(text.lstrip('\ufeff'))):
        row = [c.strip() for c in row]
        if len(row) > 1 or (row and row[0]):
            rows.append(row)
    return rows


def _nse_headers(rows):
    return [h.replace('\ufeff', '').replace('ï»¿', '').strip().strip('"\'').lower() for h in rows[0]]


def nse_symbol_stage(rows: list[list[str]], label: str) -> dict:
    """{ticker: stage} like scrapers.js extractSymbolStage: the "(13)" part of a
    stage is dropped, 'Long Term' / 'Short Term' section rows are skipped, the
    first entry for a ticker wins."""
    if not rows:
        raise LayoutError(f'NSE {label}: empty CSV')
    h = _nse_headers(rows)
    si = next((i for i, x in enumerate(h) if 'symbol' in x), -1)
    gi = next((i for i, x in enumerate(h) if 'stage' in x), -1)
    if si < 0 or gi < 0:
        raise LayoutError(f'NSE {label}: no SYMBOL/STAGE column in {rows[0]}')
    out = {}
    for row in rows[1:]:
        if len(row) <= max(si, gi):
            continue
        t = row[si].strip().strip('"\'').upper()
        if not t or 'TERM' in t:
            continue
        stage = re.sub(r'\(.*?\)', '', row[gi].strip().strip('"\'')).strip()
        out.setdefault(t, stage)
    return out


def nse_sme_symbols(rows: list[list[str]]) -> set:
    if not rows:
        return set()
    h = _nse_headers(rows)
    si = next((i for i, x in enumerate(h) if 'symbol' in x), 0)
    return {row[si].strip().strip('"\'').upper() for row in rows[1:]
            if len(row) > si and row[si].strip() and 'TERM' not in row[si].upper()}


def scrape_surveillance(sc, sid, targets, _max_pages):
    """ASM / ESM / GSM stages + SME flag, one row per ticker (full rewrite).
    Every list must arrive and parse, or nothing is written."""
    data = {}
    for label in ('ASM', 'ESM', 'GSM'):
        text = sc.get(NSE_REPORTS.format(label), save_as=f'{sid}-{label}.csv', as_text=True,
                      headers={'Accept': 'text/csv,application/json,text/plain,*/*'})
        data[label] = nse_symbol_stage(nse_csv(text), label)
        log(f'   {label}: {len(data[label])} tickers')
    text = sc.get(NSE_SME, save_as=f'{sid}-SME.csv', as_text=True, headers={'Accept': 'text/csv,*/*'})
    sme = nse_sme_symbols(nse_csv(text))
    log(f'   SME: {len(sme)} tickers')
    if not data['ASM'] or not sme:
        raise LayoutError(f'{sid}: ASM ({len(data["ASM"])}) or SME ({len(sme)}) list came back empty')
    tickers = sorted(set(data['ASM']) | set(data['ESM']) | set(data['GSM']) | sme)
    rows = [{'Ticker': t, 'ASM STAGE': data['ASM'].get(t, ''), 'ESM STAGE': data['ESM'].get(t, ''),
             'GSM STAGE': data['GSM'].get(t, ''), 'SME': 'SME' if t in sme else ''} for t in tickers]
    old = next((len(t['records']) for t in targets if t['name'] == 'github'), 0)
    if old and len(rows) < 0.5 * old:
        raise SourceError(f'{sid}: only {len(rows)} tickers vs {old} saved — not rewriting (NSE sent partial lists?)')
    log(f'   {len(rows)} tickers in total (was {old})')
    states = [{'name': t['name'], 'new': rows, 'stopped': True} for t in targets]
    return _plan(sid, 'rewrite', 4, states)


MIRROR_CAP = 5000


def scrape_mirror(_client, sid, targets, _max_pages):
    """Rows at the top of the parquet file that the Sheet does not have yet."""
    gh = next((t for t in targets if t['name'] == 'github'), {'records': []})
    sheet = next((t for t in targets if t['name'] == 'sheets'), None)
    if sheet is None:
        log('   Google Sheets not available — nothing to copy')
        return _plan(sid, 'prepend', 0, [])
    key = SOURCES[sid]['key']
    stop = {key(r) for r in sheet['records'][:4]}
    new, caught = [], False
    for r in gh['records']:
        if key(r) in stop:
            caught = True
            break
        if len(new) >= MIRROR_CAP:
            break
        new.append(r)
    if not stop:
        caught = len(new) < MIRROR_CAP
    log(f'   {len(new)} row(s) in {SOURCES[sid]["file"]} not yet in the sheet')
    return _plan(sid, 'prepend', 0, [{'name': 'sheets', 'new': new, 'stopped': caught}])


SCRAPERS = {'mirror': scrape_mirror, 'surveillance': scrape_surveillance, 'trendlyne': scrape_trendlyne, 'mw4me': scrape_mw4me, 'trades': scrape_trades, 'results': scrape_results,
            'upcoming': scrape_upcoming, 'news': scrape_news}


# ── What each target already has ───────────────────────────────────────────

def github_target(sid: str, data_dir: str) -> dict:
    cols = source_columns(sid)
    file_cols, recs = read_parquet(os.path.join(data_dir, SOURCES[sid]['file']))
    return {'name': 'github', 'records': remap(file_cols, recs, cols) if file_cols else []}


def sheets_target(sheets: Sheets, sid: str) -> dict:
    sheet_id, tab = SHEETS[sid]
    cols, kind = source_columns(sid), SOURCES[sid]['kind']
    if kind in ('upcoming', 'surveillance'):
        sheets._tab(sheet_id, tab)                 # only check the tab exists; it is rewritten
        return {'name': 'sheets', 'records': []}
    top = 4 if kind in ('news', 'mw4me', 'trendlyne', 'mirror') else None
    return {'name': 'sheets', 'records': sheets.records(sheet_id, tab, cols, top)}


# ── Apply ──────────────────────────────────────────────────────────────────

def merge_results(changes: list[dict], old: list[dict]) -> list[dict]:
    keys = {r['Ticker'].strip() for r in changes}
    merged = [dict(r) for r in changes] + [dict(r) for r in old if r['Ticker'].strip() not in keys]
    merged = [r for r in merged if not is_invalid_ticker(r['Ticker'])]
    if len(merged) < 0.9 * len([r for r in old if not is_invalid_ticker(r['Ticker'])]):
        raise SourceError(f'merge would shrink the results from {len(old)} to {len(merged)} rows — refused')
    for i, r in enumerate(merged, 1):
        r['S.No.'] = str(i)
    return merged


def apply_github(plan: dict, data_dir: str) -> dict:
    """Write the GitHub part of a plan to the parquet file. Safe to repeat:
    rows already in the file are skipped (used again after a push conflict)."""
    sid, path = plan['source'], os.path.join(data_dir, plan['file'])
    t = plan['targets'].get('github') or {'rows': []}
    rows = t['rows']
    if not rows:
        return {'written': False, 'added': 0, 'msg': 'nothing new'}

    if plan['mode'] == 'rewrite':
        write_parquet(path, plan['columns'], rows)
        return {'written': True, 'added': len(rows), 'msg': f'{len(rows)} rows'}

    columns, existing = read_parquet(path)
    if plan['mode'] == 'merge':
        merged = merge_results(rows, remap(columns, existing, RESULTS_FINAL) if columns else [])
        write_parquet(path, RESULTS_FINAL, merged)
        return {'written': True, 'added': len(rows), 'msg': t.get('note', '')}

    if not columns:
        raise SourceError(f'{plan["file"]} is missing or empty — cannot prepend (the extension also refuses)')
    if columns != plan['columns']:
        if len(columns) != len(plan['columns']):
            raise SourceError(f'{plan["file"]} has columns {columns}, expected {plan["columns"]} — not touching it')
        warn(f'{plan["file"]}: column names differ from expected, writing by position (as the extension does)')
    as_plan_names = remap(columns, existing, plan['columns'])
    key = SOURCES[sid].get('key')
    if key:
        kf = key if callable(key) else (lambda r, k=key: r[k])
        have = {kf(r) for r in as_plan_names}
        fresh = [r for r in rows if not kf(r) or kf(r) not in have]
    else:
        fp_cols = SOURCES[sid]['fp']
        have = {fingerprint(r, fp_cols) for r in as_plan_names}
        fresh = [r for r in rows if fingerprint(r, fp_cols) not in have]
    if not fresh:
        return {'written': False, 'added': 0, 'msg': 'already present'}
    new_recs = [{columns[i]: r.get(c, '') for i, c in enumerate(plan['columns'])} for r in fresh]
    write_parquet(path, columns, new_recs + existing)
    return {'written': True, 'added': len(fresh), 'msg': ''}


def apply_sheets(plan: dict, sheets: Sheets) -> dict:
    t = plan['targets'].get('sheets')
    if not t or not t['rows']:
        return {'written': False, 'added': 0, 'msg': 'nothing new'}
    sheet_id, tab = SHEETS[plan['source']]
    cols, rows = plan['columns'], t['rows']
    if plan['mode'] == 'prepend':
        sheets.prepend(sheet_id, tab, [[r.get(c, '') for c in cols] for r in rows])
        return {'written': True, 'added': len(rows), 'msg': ''}
    if plan['mode'] == 'merge':
        merged = merge_results(rows, t.get('old', []))
        sheets.rewrite(sheet_id, tab, RESULTS_FINAL, [[r.get(c, '') for c in RESULTS_FINAL] for r in merged])
        return {'written': True, 'added': len(rows), 'msg': t.get('note', '')}
    sheets.rewrite(sheet_id, tab, cols, [[r.get(c, '') for c in cols] for r in rows])
    return {'written': True, 'added': len(rows), 'msg': f'{len(rows)} rows'}


def cmd_apply(report: dict, data_dir: str, sheets: Sheets | None = None) -> tuple[int, dict]:
    """→ (exit code, {source: {'github': result, 'sheets': result}})"""
    out, code = {}, 0
    for plan in report['plans']:
        res = out.setdefault(plan['source'], {})
        try:
            res['github'] = apply_github(plan, data_dir)
        except Exception as e:                 # noqa: BLE001 — one file must not stop the others
            error(f'{plan["source"]}: could not write {plan["file"]}: {e}')
            res['github'], code = {'written': False, 'added': 0, 'msg': f'WRITE FAILED: {e}'}, 1
        if sheets is not None and 'sheets' in plan['targets']:
            try:
                res['sheets'] = apply_sheets(plan, sheets)
            except Exception as e:             # noqa: BLE001
                error(f'{plan["source"]}: Google Sheets write failed: {e}')
                res['sheets'], code = {'written': False, 'added': 0, 'msg': f'WRITE FAILED: {e}'}, 1
        log(f'{plan["source"]}: ' + ' · '.join(
            f'[{LABEL[k]}] ' + (f'+{v["added"]} {v["msg"]}'.strip() if v['written'] else v['msg'])
            for k, v in res.items()))
    return code, out


# ── Scrape command ─────────────────────────────────────────────────────────

def get_credentials():
    user = os.environ.get('SCREENER_USERNAME', '').strip()
    pw = os.environ.get('SCREENER_PASSWORD', '').rstrip('\r\n')    # a pasted secret often ends in a newline
    if (not user or not pw) and sys.stdin.isatty() and not GH:
        import getpass
        try:
            user = user or input('screener.in email: ').strip()
            pw = pw or getpass.getpass('screener.in password (not shown): ')
        except (EOFError, KeyboardInterrupt):
            user = pw = ''
    if not user or not pw:
        raise LoginError('SCREENER_USERNAME / SCREENER_PASSWORD are not set '
                         '(repo Settings → Secrets and variables → Actions)')
    return user, pw


def open_sheets(args, report) -> Sheets | None:
    if args.no_sheets:
        return None
    creds = os.environ.get('GOOGLE_CREDENTIALS', '').strip()
    if not creds:
        log('ℹ️  GOOGLE_CREDENTIALS not set — Google Sheets skipped, GitHub only.')
        report['sheets_off'] = 'GOOGLE_CREDENTIALS not set'
        return None
    try:
        sh = Sheets(creds)
        log(f'📗 Google Sheets on (service account {sh.client_email})')
        return sh
    except SheetsError as e:
        error(f'Google Sheets: {e}')
        report['sheets_off'] = str(e)
        return None


def _scrape_one(client, sid, args, report, sheets):
    """Scrape one source into report; LoginError/BlockedError propagate."""
    cfg = SOURCES[sid]
    log(f'\n━━ {sid} → {cfg["file"]}' + (f' + sheet {SHEETS[sid][1]}' if sheets else ''))
    if client is not None:
        client.set_pace(PAGE_DELAY)
    max_pages = args.max_pages or cfg['max_pages']
    try:
        targets = [github_target(sid, args.data_dir)]
        log(f'   [GH] {len(targets[0]["records"])} rows already in {cfg["file"]}')
        if sheets is not None:
            try:
                targets.append(sheets_target(sheets, sid))
                log(f'   [GS] {len(targets[1]["records"])} rows read from {SHEETS[sid][1]}')
            except SheetsError as e:
                error(f'{sid}: Google Sheets skipped for this source: {e}')
                report['sheets_failed'][sid] = str(e)
        plan = SCRAPERS[cfg['kind']](client, sid, targets, max_pages)
    except (LoginError, BlockedError):
        raise
    except SourceError as e:
        error(str(e))
        report['failed'][sid] = str(e)
        return
    except Exception as e:                     # noqa: BLE001 — a parser bug must not stop the other sources
        msg = f'{sid}: unexpected {type(e).__name__}: {e}'
        error(msg)
        report['failed'][sid] = msg
        return
    for name, t in plan['targets'].items():
        if not t['caught_up'] and plan['mode'] == 'prepend' and t['rows']:
            warn(f'{sid} [{LABEL[name]}]: read {max_pages} pages without reaching rows already saved — '
                 f'there may be a gap below the {len(t["rows"])} new rows. Run once with a larger max pages.')
    log(f'   ✓ {plan["pages"]} page(s) read · ' + ' · '.join(
        f'[{LABEL[k]}] {len(v["rows"])} to save' for k, v in plan['targets'].items()))
    report['plans'].append(plan)


def cmd_scrape(args, sheets: Sheets | None) -> tuple[int, dict]:
    sources = resolve_sources(args.sources)
    if not args.force:
        state = load_state(args.data_dir)
        for sid in list(sources):
            at = done_today(state, sid)
            if at:
                report_skip = args._report.setdefault('done_today', {})
                report_skip[sid] = at
                log(f'⏭  {sid}: already done today at {at} IST — skipped (use force to run again)')
                sources.remove(sid)
    on_screener = [s for s in sources if SOURCES[s].get('site', 'screener') == 'screener']
    public = {'mw4me': MoneyWorks4Me, 'trendlyne': Trendlyne, 'nse': NSE}      # no login
    report = args._report

    # 1) screener.in — one login, sources one by one
    if on_screener:
        sc = None
        try:
            user, pw = get_credentials()
            sc = Screener(user, pw, save_html=args.save_html)
            sc.login()
            for n, sid in enumerate(on_screener):
                if n:
                    sc.pause_between_sources()
                _scrape_one(sc, sid, args, report, sheets)
        except (LoginError, BlockedError) as e:
            error(str(e))
            report['fatal'] = str(e)
            done = {p['source'] for p in report['plans']} | set(report['failed'])
            for sid in on_screener:
                if sid not in done:
                    report['failed'][sid] = 'skipped — ' + str(e)[:120]
        finally:
            report['pages_fetched'] += sc.pages_fetched if sc else 0

    # 2) MoneyWorks4Me, Trendlyne — no login; a block stops only that source
    first = not on_screener
    for site, client_cls in public.items():
        todo = [s for s in sources if SOURCES[s].get('site') == site]
        if not todo:
            continue
        if not first:
            time.sleep(random.uniform(*BETWEEN_SOURCES))
        first = False
        client = client_cls(save_html=args.save_html)
        for sid in todo:
            try:
                _scrape_one(client, sid, args, report, sheets)
            except BlockedError as e:
                error(str(e))
                report['failed'][sid] = str(e)
        report['pages_fetched'] += client.pages_fetched

    # 3) no website: copy saved rows to the Sheets
    for sid in [s for s in sources if SOURCES[s].get('site') == 'local']:
        _scrape_one(None, sid, args, report, sheets)

    if not report['failed']:
        code = 0
    else:
        code = 2 if not report['plans'] and not report.get('done_today') else 1
    return code, report


def pending_for_github(report: dict) -> dict:
    """What `apply` needs after a push conflict: the GitHub rows only."""
    return {'started': report['started'], 'state_updates': report.get('state_updates', {}), 'plans': [
        {**{k: v for k, v in p.items() if k != 'targets'},
         'targets': {'github': p['targets']['github']}} for p in report['plans'] if 'github' in p['targets']]}


# ── Reporting ──────────────────────────────────────────────────────────────

SHORT_NAMES = {'latestResults': 'Results', 'upcomingResults': 'Upcoming', 'bulkTrades': 'Bulk',
               'blockTrades': 'Block', 'sastTrades': 'SAST', 'insiderTrades': 'Insider',
               'news': 'News', 'mw4meNews': 'MW4Me', 'trendlyneNews': 'Trendlyne', 'surveillance': 'NSE SM',
               'trendlyneSheet': 'Trendlyne→Sheet'}


def _cell(plan, name, res, dry_run):
    t = plan['targets'].get(name)
    if t is None:
        return '–'
    if dry_run:
        s = f'{len(t["rows"])} to save'
    elif res is None:
        s = 'not applied'
    elif res['written']:
        s = f'+{res["added"]} {res["msg"]}'.strip()
    else:
        s = res['msg']
    if not t['caught_up'] and plan['mode'] == 'prepend' and t['rows']:
        s += ' ⚠️ possible gap'
    return s


def write_summary(report: dict, results: dict | None, dry_run: bool):
    results = results or {}
    lines = ['## Terminal data sync (screener.in, MoneyWorks4Me, Trendlyne, NSE)' + (' (dry run — nothing written)' if dry_run else ''), '',
             '| Source | Pages | GitHub parquet | Google Sheet |', '|---|---|---|---|']
    for plan in report['plans']:
        r = results.get(plan['source'], {})
        gs = _cell(plan, 'sheets', r.get('sheets'), dry_run)
        if plan['source'] in report['sheets_failed']:
            gs = '❌ ' + report['sheets_failed'][plan['source']][:150]
        lines.append(f'| {plan["source"]} | {plan["pages"]} | {_cell(plan, "github", r.get("github"), dry_run)} | {gs} |')
    for sid, msg in report['failed'].items():
        lines.append(f'| {sid} | – | ❌ {msg[:200]} | – |')
    for sid, at in report.get('done_today', {}).items():
        lines.append(f'| {sid} | – | ✔ done today at {at} — skipped | ✔ |')
    if report['fatal']:
        lines += ['', f'**Stopped:** {report["fatal"]}']
    if report.get('sheets_off'):
        lines += ['', f'Google Sheets off: {report["sheets_off"]}']
    lines += ['', f'Pages fetched: {report.get("pages_fetched", 0)}']
    text_out = '\n'.join(lines) + '\n'
    path = os.environ.get('GITHUB_STEP_SUMMARY')
    if path:
        with open(path, 'a', encoding='utf-8') as f:
            f.write(text_out)
    log('\n' + text_out)


def short_status(report: dict, results: dict | None, dry_run: bool) -> str:
    """A few lines for the Telegram message."""
    results = results or {}
    parts, sheet_bad, bad = [], [], bool(report['failed'])
    for plan in report['plans']:
        name, r = SHORT_NAMES.get(plan['source'], plan['source']), results.get(plan['source'], {})
        gh = r.get('github')
        if dry_run:
            n = len((plan['targets'].get('github') or {'rows': []})['rows'])
        elif gh and gh['msg'].startswith('WRITE FAILED'):
            parts.append(f'{name} ❌')
            bad = True
            continue
        else:
            n = gh['added'] if gh and gh['written'] else 0
        t = plan['targets'].get('github') or plan['targets'].get('sheets') or {'rows': [], 'caught_up': True}
        if 'github' not in plan['targets']:
            gs0 = r.get('sheets')
            n = len(t['rows']) if dry_run else (gs0['added'] if gs0 and gs0['written'] else 0)
        gap = ' ⚠️gap' if not t['caught_up'] and plan['mode'] == 'prepend' and t['rows'] else ''
        parts.append((f'{name} +{n}' if n else f'{name} 0') + gap)
        gs = r.get('sheets')
        if plan['source'] in report['sheets_failed'] or (gs and gs['msg'].startswith('WRITE FAILED')):
            sheet_bad.append(name)
    for sid in report['failed']:
        parts.append(f'{SHORT_NAMES.get(sid, sid)} ❌')
    for sid in report.get('done_today', {}):
        parts.append(f'{SHORT_NAMES.get(sid, sid)} ✔')
    bad = bad or bool(sheet_bad)
    icon = '❌' if report['failed'] and not report['plans'] and not report.get('done_today') else ('⚠️' if bad else '✅')
    when = ist_today().strftime('%d-%b %H:%M')
    lines = [f'{icon} Terminal sync {when} IST' + (' (dry run)' if dry_run else ''), ' · '.join(parts)]
    if report.get('sheets_off'):
        lines.append('Sheets: off — ' + report['sheets_off'][:120])
    elif sheet_bad:
        lines.append('Sheets ❌ ' + ', '.join(sheet_bad))
    elif report['plans']:
        lines.append('Sheets ✅')
    if report.get('done_today'):
        lines.append('✔ = already done today, skipped')
    if report['fatal']:
        lines.append('Stopped: ' + report['fatal'][:150])
    for sid, msg in list(report['failed'].items())[:3]:
        if not msg.startswith('skipped'):
            lines.append(f'{SHORT_NAMES.get(sid, sid)}: {msg[:150]}')
    lines.append(f'{report.get("pages_fetched", 0)} pages read')
    return '\n'.join(lines)


# ── Main ───────────────────────────────────────────────────────────────────

def main(argv=None) -> int:
    p = argparse.ArgumentParser(description='Update screener.in / MoneyWorks4Me data (see the top of this file).')
    sub = p.add_subparsers(dest='cmd', required=True)
    for name in ('run', 'scrape'):
        sp = sub.add_parser(name)
        sp.add_argument('--sources', default='all', help='all, or a list like "bulk,block,news"')
        sp.add_argument('--max-pages', type=int, default=0, help='page limit per source (default: per source)')
        sp.add_argument('--data-dir', default='.', help='folder holding the parquet files')
        sp.add_argument('--save-html', default=None, help='also save every fetched page here (debugging)')
        sp.add_argument('--dry-run', action='store_true', help='read only, write nothing anywhere')
        sp.add_argument('--no-sheets', action='store_true', help='leave Google Sheets alone')
        sp.add_argument('--force', action='store_true', help='run sources even if already done today')
        sp.add_argument('--out', default=None, help='save the pending GitHub rows to this JSON file')
        sp.add_argument('--status-file', default=None, help='write the short status (Telegram text) here')
    ap = sub.add_parser('apply', help='write saved GitHub rows again (after a push conflict)')
    ap.add_argument('pending', help='JSON file from "--out"')
    ap.add_argument('--data-dir', default='.')
    args = p.parse_args(argv)

    if args.cmd == 'apply':
        with open(args.pending, encoding='utf-8') as f:
            pending = json.load(f)
        code, _ = cmd_apply(pending, args.data_dir, sheets=None)
        save_state(args.data_dir, pending.get('state_updates', {}))
        return code

    if args.max_pages < 0:
        p.error('--max-pages must be positive')
    if args.cmd == 'scrape':
        args.no_sheets = True                 # Sheets are written only by "run"
    resolve_sources(args.sources)             # bad names fail before any login
    args._report = {'started': ist_today().isoformat(timespec='seconds'), 'plans': [], 'failed': {},
                    'fatal': None, 'pages_fetched': 0, 'sheets_failed': {}, 'sheets_off': None}
    sheets = open_sheets(args, args._report)
    code, report = cmd_scrape(args, sheets)

    results = None
    if args.cmd == 'run' and not args.dry_run:
        apply_code, results = cmd_apply(report, args.data_dir, sheets)
        code = max(code, apply_code)
        report['state_updates'] = state_updates(report, results,
                                                bool(os.environ.get('GOOGLE_CREDENTIALS', '').strip())
                                                and not args.no_sheets)
        save_state(args.data_dir, report['state_updates'])
    if args.out:
        tmp = args.out + '.tmp'
        with open(tmp, 'w', encoding='utf-8') as f:
            json.dump(pending_for_github(report), f, ensure_ascii=False)
        os.replace(tmp, args.out)
    if args.dry_run:
        for plan in report['plans']:
            for name, t in plan['targets'].items():
                log(f'\n{plan["source"]} [{LABEL[name]}]: first rows that would be saved:')
                for r in t['rows'][:3]:
                    log('   ' + json.dumps(r, ensure_ascii=False))
    write_summary(report, results, args.dry_run)
    status = short_status(report, results, args.dry_run)
    log('\n' + status)
    if args.status_file:
        with open(args.status_file, 'w', encoding='utf-8') as f:
            f.write(status + '\n')
    if report['sheets_off'] and os.environ.get('GOOGLE_CREDENTIALS', '').strip() and not args.dry_run:
        code = max(code, 1)                    # creds given but unusable: show the run as failed
    return code


if __name__ == '__main__':
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        error('interrupted')
        sys.exit(2)
