#!/usr/bin/env python3
"""
mf_portfolio.py - what Indian mutual funds BOUGHT and SOLD each month.

Source: RupeeVest "Mutual Fund Portfolio Tracker" JSON (the data behind
https://www.rupeevest.com/Mutual-Fund-Portfolio-Tracker)
  /home/get_search_data                         every scheme (one per portfolio)
  /home/get_mf_portfolio_tracker?schemecode=N   last 4 months of holdings:
                                                exact share count + % of AUM

Share counts come straight from the AMC monthly disclosures, so a buy/sell is
an exact change in shares, not an estimate. Each call returns 4 months, so
the first run already gives 3 months of buy/sell; history then grows by one
month every month (25 months kept).

Run daily: a scheme is re-downloaded only until its new month shows up
(AMCs publish by the 10th; RupeeVest updates a few days later).

Files written (repo root):
  MF_Holdings.parquet       Month x Scheme x Stock: shares, % AUM, value
  MF_BuySell.parquet        Month x Scheme x Stock: New/Buy/Sell/Exit/Hold
  MF_Stock_Monthly.parquet  Month x Stock: funds buying/selling, net Rs cr
  MF_state.json             per-scheme latest month / last check
  MF_name_map.json          stock -> NSE ticker / BSE code / listing type
                            (auto-matched; manual fix: set "ticker" + "manual": true)
  MF_meta.json              run time + coverage per month
  MF_review.csv             stocks whose ticker may need a manual fix

Usage:
  python mf_portfolio.py                 fetch new months + build (daily)
  python mf_portfolio.py build           rebuild outputs from saved holdings
  python mf_portfolio.py review          only refresh MF_review.csv (after a manual fix)
  python mf_portfolio.py all --force     re-download every scheme
  python mf_portfolio.py all --limit 20  quick test

Needs: pandas pyarrow requests   (rapidfuzz optional: better name matching)
"""

from __future__ import annotations

import difflib
import io
import json
import os
import re
import sys
import threading
import time
from concurrent.futures import CancelledError, ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone

import numpy as np
import pandas as pd
import requests

HERE = os.path.dirname(os.path.abspath(__file__))
F_SNAP = os.path.join(HERE, "MF_Holdings.parquet")
F_CHG = os.path.join(HERE, "MF_BuySell.parquet")
F_STOCK = os.path.join(HERE, "MF_Stock_Monthly.parquet")
F_STATE = os.path.join(HERE, "MF_state.json")
F_NAMEMAP = os.path.join(HERE, "MF_name_map.json")
F_META = os.path.join(HERE, "MF_meta.json")
F_REVIEW = os.path.join(HERE, "MF_review.csv")
F_NAMES = os.path.join(HERE, "namesMap.parquet")   # Ticker, Name (already in repo)

BASE = "https://www.rupeevest.com"
WORKERS = 2               # parallel requests - keep it low, RupeeVest is a small site
REQUEST_PAUSE = 0.5       # seconds before every request (per worker)
BACKOFF = [15, 45, 120]   # seconds to wait after a 429/5xx before retrying
MAX_CONSEC_FAILS = 12     # this many failures in a row -> stop, resume next run
MIN_COVERAGE = 0.5        # build a month only if >= 50% of the usual schemes have it
KEEP_MONTHS = 25
NON_EQUITY_RECHECK_DAYS = 30
HOLD_PCT = 0.5            # |share change| below this % = Hold
INSTRUMENT_RE = re.compile(r"\brights?\b|partly|\bpp\b|\*\*|@|\$\$|warrant|\bncd\b|preference|\bdvr\b", re.I)
HEDGED_RE = r"Arbitrage|Long ?- ?Short|Equity Savings"   # equity largely hedged with futures
REVIEW_MIN_CR = 25        # review list: ignore stocks funds hold less than this (Rs cr)
SPLIT_FACTORS = [1.5, 2, 2.5, 3, 4, 5, 6, 10, 20]
IST = timezone(timedelta(hours=5, minutes=30))

# Schemes that never hold stocks - skipped without a request
SKIP_NAME = re.compile(
    r"liquid|overnight|gilt|money market|ultra short|low duration|short duration|"
    r"medium duration|medium to long|long duration|credit risk|floater|floating|"
    r"corporate bond|banking ?(?:&|and) ?psu|dynamic bond|fixed maturity|\bfmp\b|"
    r"interval|\bgold\b|silver|constant maturity|crisil ibx|\bsdl\b|g-?sec|"
    r"target maturity|t-?bill|income fund|debt|bond", re.I)

S = requests.Session()
S.headers.update({
    "User-Agent": ("Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
                   "(KHTML, like Gecko) Chrome/131.0 Safari/537.36"),
    "X-Requested-With": "XMLHttpRequest",
    "Referer": f"{BASE}/Mutual-Fund-Portfolio-Tracker",
})


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


class SiteDown(Exception):
    """RupeeVest keeps refusing: stop for today, resume on the next run."""


_fails = 0                 # consecutive failed requests (all threads)
_lock = threading.Lock()


def get_json(path, params=None, tries=4):
    """Polite GET: a pause before every call, long back-off on 429/5xx."""
    global _fails
    for i in range(tries):
        if _fails >= MAX_CONSEC_FAILS:
            raise SiteDown(f"{_fails} failed requests in a row")
        time.sleep(REQUEST_PAUSE)
        try:
            r = S.get(BASE + path, params=params, timeout=40)
            if r.status_code in (404, 500):
                # this one scheme has no data (closed/merged); the site is fine
                with _lock:
                    _fails = 0
                return {"_no_data": r.status_code}
            if r.status_code in (429, 502, 503, 504):
                raise requests.HTTPError(f"HTTP {r.status_code}")
            r.raise_for_status()
            data = r.json()
            with _lock:
                _fails = 0
            return data
        except Exception as e:  # noqa: BLE001
            with _lock:
                _fails += 1
            if i == tries - 1:
                log(f"  ! {path} {params}: {e}")
                return None
            time.sleep(BACKOFF[i])


# --------------------------------------------------------------------------
# Fetch
# --------------------------------------------------------------------------
def list_schemes() -> pd.DataFrame:
    d = get_json("/home/get_search_data") or {}
    rows = []
    for x in d.get("search_data", []):
        house = next((v for k, v in x.items() if "fund_house" in k), None)
        rows.append({"SchemeCode": str(x["schemecode"]), "Scheme": x.get("s_name"),
                     "FundHouse": house})
    if not rows:
        return pd.DataFrame()
    df = pd.DataFrame(rows).drop_duplicates("SchemeCode")
    log(f"schemes listed: {len(df)}")
    return df


def fetch_scheme(code: str):
    d = get_json("/home/get_mf_portfolio_tracker", {"schemecode": code})
    if d is None:
        return None                                  # network trouble: retry next run
    if d.get("_no_data") or not d.get("fund_info"):
        return {"name": None, "cls": None, "rows": []}   # no holdings: recheck in 30 days
    info = d["fund_info"][0]
    names = d.get("stock_mapping") or {}
    aums = [pd.to_numeric(a.get("aum"), errors="coerce") for a in d.get("MonthwiseAUM") or []]
    rows = []
    for i, month_rows in enumerate(d.get("stock_data") or []):
        aum = aums[i] if i < len(aums) else np.nan
        for r in month_rows:
            pct = pd.to_numeric(r.get("percent_aum"), errors="coerce")
            rows.append({
                "Month": (r.get("invdate") or "")[:7],
                "PortfolioDate": (r.get("invdate") or "")[:10],
                "FinCode": str(r.get("fincode")),
                "Stock": names.get(str(r.get("fincode"))),
                "Shares": pd.to_numeric(r.get("noshares"), errors="coerce"),
                "Weight_Pct": pct,
                "Value_Cr": round(pct / 100 * aum, 2) if pd.notna(aum) else np.nan,
                "SchemeAUM_Cr": aum,
            })
    return {"name": info.get("s_name"), "cls": info.get("classification"), "rows": rows}


def _sname(s) -> str:
    s = str(s).lower().replace("&", " and ").replace("(i)", " india ")
    s = re.sub(r"^\s*(eq|equity)\s*-\s*", "", s)                # "EQ - RADIANT CASH ..."
    s = re.sub(r"(?<=\b[a-z])\.(?=[a-z]\b)", "", s)          # E.I.D -> EID
    s = re.sub(r"\b(ltd|limited|co|company|corp|corporation|inc|plc|the)\b\.?", " ", s)
    return " ".join(re.sub(r"[^a-z0-9 ]", " ", s).split())


NSE_LISTS = "https://nsearchives.nseindia.com/content/equities/"
# Signs of a foreign company (used only for stocks with no NSE/BSE match)
FOREIGN_RE = re.compile(
    r"\b(inc|corp|plc|adr|gdr|ag|nv|sa|se|spa|kk|ord|usd[\d.]*|com|cl-? ?[abc]|"
    r"class [abc]|registered shares|ordinary shares|co|company|corporation|holdings?|group)\b\.?", re.I)


def _bse_list(hdr):
    """BSE daily bhavcopy (latest trading day) -> {name_key: (bse_code, bse_symbol)}."""
    day = datetime.now(IST).date()
    for back in range(1, 10):
        d = day - timedelta(days=back)
        if d.weekday() >= 5:
            continue
        url = ("https://www.bseindia.com/download/BhavCopy/Equity/"
               f"BhavCopy_BSE_CM_0_0_0_{d:%Y%m%d}_F_0000.CSV")
        try:
            r = requests.get(url, headers=hdr, timeout=40)
            if r.status_code != 200 or not r.text.startswith("TradDt"):
                continue
            df = pd.read_csv(io.StringIO(r.text))
            df = df[df["FinInstrmTp"] == "STK"]
            return {_sname(n): (str(c), s) for n, c, s in
                    zip(df["FinInstrmNm"], df["FinInstrmId"], df["TckrSymb"])}
        except Exception as e:  # noqa: BLE001
            log(f"  ! BSE bhavcopy {d}: {e}")
    return {}


def _nse_lists():
    """NSE's official files: company list, SME list, name and symbol changes.
    Returns ({name_key: symbol}, {old_symbol: new_symbol}, current symbols)."""
    hdr = {"User-Agent": S.headers["User-Agent"]}
    names, sym_chg, current = {}, {}, set()

    def csv(name):
        try:
            r = requests.get(NSE_LISTS + name, headers=hdr, timeout=40)
            r.raise_for_status()
            df = pd.read_csv(io.StringIO(r.text))
            df.columns = [c.strip().upper() for c in df.columns]
            return df
        except Exception as e:  # noqa: BLE001
            log(f"  ! NSE list {name}: {e}")
            return None

    for f in ("EQUITY_L.csv", "SME_EQUITY_L.csv"):
        df = csv(f)
        if df is not None:
            current |= set(df["SYMBOL"].str.strip())
            for s, n in zip(df["SYMBOL"].str.strip(), df["NAME OF COMPANY"]):
                names.setdefault(_sname(n), s)
    df = csv("namechange.csv")          # old company name -> symbol
    if df is not None:
        for s, old, new in zip(df["SYMBOL"].str.strip(), df["OLD NAME OF THE COMPANY"],
                               df["NEW NAME OF THE COMPANY"]):
            names.setdefault(_sname(new), s)
            names.setdefault(_sname(old), s)
    df = csv("symbolchange.csv")        # old symbol -> new symbol
    if df is not None:
        for old, new in zip(df["OLD SYMBOL"].str.strip(), df["NEW SYMBOL"].str.strip()):
            sym_chg[old] = new
    return names, sym_chg, current


def ticker_info(snap: pd.DataFrame) -> pd.DataFrame:
    """FinCode -> Ticker + Listing (NSE / BSE / Foreign / Not listed in India), cached in
    MF_name_map.json.

    Matching, in order, over every spelling funds use for the stock:
      1. your namesMap.parquet            (exact / no-space / truncated name)
      2. NSE company list + SME list      (official names)
      3. NSE name-change list             (old names: Adani Wilmar -> AWL)
      4. fuzzy match on all of the above
    then NSE symbol changes are applied (old ticker -> current ticker).
    Unmatched stocks are retried every run. Manual fix: put the ticker in
    MF_name_map.json with "manual": true - manual entries are never changed."""
    cache = json.load(open(F_NAMEMAP)) if os.path.exists(F_NAMEMAP) else {}
    names = (snap.dropna(subset=["Stock"]).groupby(["FinCode", "Stock"]).size()
                 .sort_values(ascending=False).reset_index()
                 .groupby("FinCode")["Stock"].apply(list).to_dict())
    todo = {f: ns for f, ns in names.items()
            if not cache.get(f, {}).get("manual")
            and (f not in cache or not cache[f].get("ticker") or "method" not in cache[f])}
    if todo:
        own = {}
        if os.path.exists(F_NAMES):
            nm = pd.read_parquet(F_NAMES)
            own = {_sname(n): t for t, n in zip(nm["Ticker"], nm["Name"])}
        nse, sym_chg, current = _nse_lists()
        bse = _bse_list({"User-Agent": S.headers["User-Agent"]})
        bse_nospace = {k.replace(" ", ""): v for k, v in bse.items()}
        valid = set(own.values()) | current
        index = {**nse, **own}                       # your names win on clashes
        nospace = {k.replace(" ", ""): t for k, t in index.items()}
        keys = list(index)

        def exact(k):
            if k in index:
                return index[k]
            if k.replace(" ", "") in nospace:
                return nospace[k.replace(" ", "")]
            if len(k) >= 15:                          # truncated names
                hits = {index[x] for x in keys if x.startswith(k)}
                if len(hits) == 1:
                    return hits.pop()
            return None
        def same_first_word(a, b):
            # "asm technologies" must not match "acs technologies"
            return a.split()[:1] == b.split()[:1]
        try:
            from rapidfuzz import fuzz, process

            def fuzzy(k):
                for cand, _, _ in process.extract(k, keys, scorer=fuzz.token_sort_ratio,
                                                  score_cutoff=92, limit=5):
                    if same_first_word(k, cand):
                        return index[cand]
                return None
        except ImportError:
            def fuzzy(k):
                for cand in difflib.get_close_matches(k, keys, n=5, cutoff=0.92):
                    if same_first_word(k, cand):
                        return index[cand]
                return None

        def current_symbol(t):
            seen = set()
            while t in sym_chg and t not in seen:     # follow renames of the ticker
                seen.add(t)
                t = sym_chg[t]
            return t if (not valid or t in valid) else None

        def resolve(find, keys_f):
            # first spelling that leads to a ticker that trades on NSE today
            # (an old name can point to a retired symbol: try the next one)
            for k in keys_f:
                x = find(k)
                x = current_symbol(x) if x else None
                if x:
                    return x
            return None

        def bse_hit(k):
            return bse.get(k) or bse_nospace.get(k.replace(" ", ""))

        # stocks held only by "International" funds are foreign
        cls = snap.groupby("FinCode")["Classification"].agg(
            lambda c: c.fillna("").str.contains("International", case=False).all())
        intl_only = set(cls[cls].index)

        for f, ns in todo.items():
            keys_f = [_sname(n) for n in ns]
            t, method = resolve(exact, keys_f), "exact"
            if not t:
                t, method = resolve(fuzzy, keys_f), "fuzzy"
            b = None if t else next((bse_hit(k) for k in keys_f if bse_hit(k)), None)
            indian = bool(re.search(r"\b(india|bharat|hindustan)\b", ns[0], re.I))  # most common spelling
            foreign = not indian and (f in intl_only or any(FOREIGN_RE.search(n) for n in ns))
            listing = ("NSE" if t else "BSE" if b else
                       "Foreign" if foreign else "Not listed in India")
            cache[f] = {"name": ns[0], "ticker": t, "listing": listing,
                        "method": method if t else None,
                        "bse_code": b[0] if b else None, "bse_symbol": b[1] if b else None}
        with open(F_NAMEMAP, "w") as fh:
            json.dump(cache, fh, indent=1, sort_keys=True)
        hit = sum(bool(cache[f]["ticker"]) for f in todo)
        log(f"ticker map: {hit}/{len(todo)} stocks matched to NSE tickers")
    out = pd.DataFrame.from_dict(cache, orient="index")
    for c in ("listing", "bse_code"):
        if c not in out:
            out[c] = None
    out["listing"] = out["listing"].fillna(out["ticker"].map(lambda t: "NSE" if t else "Not listed in India"))
    return out.rename(columns={"ticker": "Ticker", "listing": "Listing", "bse_code": "BSE_Code"})[
        ["Ticker", "Listing", "BSE_Code"]]


def split_shared_tickers(snap: pd.DataFrame) -> pd.DataFrame:
    """Two RupeeVest stock codes (FinCode) that matched the same ticker:

      a different instrument  -> name says so (Rights, Partly Paid, **, @, $$,
                                 warrants) or it is a foreign namesake (Pfizer
                                 Inc vs Pfizer Ltd). Only the main code keeps
                                 the ticker; the other is "Other instrument" /
                                 "Foreign".
      otherwise               -> the same share under two codes (a re-code or
                                 a rename some AMCs still report by the old
                                 name: Novartis India -> Evonile Pharma). The
                                 codes are merged, so it is not a fake exit
                                 plus a fake entry.
    """
    t = snap.dropna(subset=["Ticker"])
    multi = t.groupby("Ticker")["FinCode"].nunique()
    multi = multi[multi > 1].index
    if not len(multi):
        return snap
    remap, untick = {}, set()
    for tick in multi:
        g = t[t["Ticker"] == tick]
        names = g.groupby("FinCode")["Stock"].apply(lambda x: " | ".join(x.dropna().astype(str).unique()))
        value = g.groupby("FinCode")["Value_Cr"].sum()
        latest = g.groupby("FinCode")["Month"].max()
        main = max(value.index, key=lambda f: (latest[f], value[f]))   # current code, biggest
        main_foreign = bool(re.search(FOREIGN_RE, names[main]))
        for f in value.index:
            if f == main:
                continue
            other_instrument = bool(re.search(INSTRUMENT_RE, names[f]))
            namesake = bool(re.search(FOREIGN_RE, names[f])) != main_foreign
            if other_instrument or namesake:
                untick.add(f)
            else:
                remap[f] = main
    snap = snap.copy()
    if untick:
        m = snap["FinCode"].isin(untick)
        foreign = snap.loc[m, "Stock"].fillna("").str.contains(FOREIGN_RE.pattern, case=False, regex=True)
        snap.loc[m, "Ticker"] = None
        snap.loc[m, "Listing"] = np.where(foreign, "Foreign", "Other instrument")
    if remap:
        snap["FinCode"] = snap["FinCode"].replace(remap)
        key = ["SchemeCode", "Month", "FinCode"]
        agg = {c: "first" for c in snap.columns if c not in key}
        agg.update(Shares="sum", Value_Cr="sum", Weight_Pct="sum")
        snap = snap.groupby(key, as_index=False).agg(agg)
        snap["Stock"] = snap["FinCode"].map(stock_names(snap)).fillna(snap["Stock"])
    log(f"shared tickers: {len(untick)} other instruments kept apart, {len(remap)} re-coded stocks merged")
    return snap


def stock_names(snap: pd.DataFrame) -> pd.Series:
    """FinCode -> most common spelling of the company name."""
    return (snap.dropna(subset=["Stock"]).groupby(["FinCode", "Stock"]).size()
                .sort_values(ascending=False).reset_index()
                .drop_duplicates("FinCode").set_index("FinCode")["Stock"])


def prev_month(d: datetime) -> str:
    return (d.replace(day=1) - timedelta(days=1)).strftime("%Y-%m")


def fetch(force=False, limit=None, workers=WORKERS):
    try:
        schemes = list_schemes()
    except SiteDown:
        schemes = pd.DataFrame()
    if schemes.empty:
        log("could not get the scheme list from RupeeVest; nothing to do")
        return pd.read_parquet(F_SNAP) if os.path.exists(F_SNAP) else pd.DataFrame()
    schemes = schemes[~schemes["Scheme"].fillna("").str.contains(SKIP_NAME)]
    if limit:
        schemes = schemes.head(limit)
    state = json.load(open(F_STATE)) if os.path.exists(F_STATE) else {}
    today = datetime.now(IST)
    target = prev_month(today)

    def due(code):
        st = state.get(code)
        if force or not st:
            return True
        if st.get("equity") is False:
            last = datetime.strptime(st["checked"], "%Y-%m-%d").replace(tzinfo=IST)
            return (today - last).days >= NON_EQUITY_RECHECK_DAYS
        return (st.get("latest") or "") < target

    todo = schemes[[due(c) for c in schemes["SchemeCode"]]]
    log(f"target month {target}: {len(todo)} of {len(schemes)} schemes to download")
    snap = pd.read_parquet(F_SNAP) if os.path.exists(F_SNAP) else pd.DataFrame()
    if todo.empty:
        return snap

    frames, t0, stopped = [], time.time(), False
    with ThreadPoolExecutor(workers) as ex:
        futs = {ex.submit(fetch_scheme, c): r for c, r in zip(todo["SchemeCode"], todo.itertuples())}
        for n, f in enumerate(as_completed(futs), 1):
            r = futs[f]
            try:
                res = f.result()
            except CancelledError:
                continue
            except SiteDown as e:
                if not stopped:
                    log(f"  ! RupeeVest not responding ({e}); saving what we have, "
                        "the rest is retried next run")
                    stopped = True
                    for other in futs:
                        other.cancel()
                continue
            st = state.setdefault(r.SchemeCode, {})
            st["checked"] = today.strftime("%Y-%m-%d")
            if res is None:
                continue
            st["equity"] = bool(res["rows"])
            if res["rows"]:
                df = pd.DataFrame(res["rows"])
                st["latest"] = df["Month"].max()
                # Holdings are per scheme: Direct and Regular plans share one
                # portfolio, so drop the plan tag RupeeVest uses ("-Reg(G)").
                name = re.sub(r"\s*-?\s*(Reg|Dir|Direct|Regular)?\s*\(G\)\s*$", "",
                              res["name"] or r.Scheme or "").strip()
                df["SchemeCode"], df["Scheme"], df["FundHouse"] = r.SchemeCode, name, r.FundHouse
                df["Classification"] = res["cls"]
                frames.append(df)
            if n % 200 == 0:
                log(f"  {n}/{len(todo)} done ({time.time() - t0:.0f}s)")
    with open(F_STATE, "w") as fh:
        json.dump(state, fh, indent=0, sort_keys=True)
    log(f"downloaded {len(frames)} equity schemes in {time.time() - t0:.0f}s")
    if not frames:
        return snap

    new = pd.concat(frames, ignore_index=True)
    new = new[new["Month"].str.len() == 7]
    if not snap.empty:
        keyed = new[["SchemeCode", "Month"]].drop_duplicates()
        snap = (snap.merge(keyed, how="left", indicator=True)
                    .query("_merge == 'left_only'").drop(columns="_merge"))
        snap = pd.concat([snap, new], ignore_index=True)
    else:
        snap = new
    months = sorted(snap["Month"].unique())[-KEEP_MONTHS:]
    snap = snap[snap["Month"].isin(months)]
    info = ticker_info(snap)
    snap["Ticker"] = snap["FinCode"].map(info["Ticker"])
    name = snap["Scheme"].fillna("")
    snap["IsPassive"] = (snap["Classification"].fillna("").str.contains("Index|ETF", case=False)
                         | name.str.contains(r"\bETF\b|Index|Nifty|Sensex|BSE ", case=False))
    cols = ["Month", "PortfolioDate", "SchemeCode", "Scheme", "FundHouse", "Classification",
            "IsPassive", "SchemeAUM_Cr", "FinCode", "Stock", "Ticker", "Shares",
            "Weight_Pct", "Value_Cr"]
    snap = snap[cols].sort_values(["Month", "SchemeCode", "Value_Cr"],
                                  ascending=[True, True, False]).reset_index(drop=True)
    snap.to_parquet(F_SNAP, index=False)
    log(f"MF_Holdings: {len(snap)} rows, months {months[0]}..{months[-1]}")
    return snap


# --------------------------------------------------------------------------
# Build buy / sell
# --------------------------------------------------------------------------
def _next_month(m: str) -> str:
    return (pd.Period(m, "M") + 1).strftime("%Y-%m")


def build(snap=None):
    if snap is None:
        if not os.path.exists(F_SNAP):
            log("no holdings yet - run fetch first")
            return
        snap = pd.read_parquet(F_SNAP)
    snap = snap.copy()
    info = ticker_info(snap)
    snap["Ticker"] = snap["FinCode"].map(info["Ticker"])
    snap["Listing"] = snap["FinCode"].map(info["Listing"]).fillna("Not listed in India")
    snap["BSE_Code"] = snap["FinCode"].map(info["BSE_Code"])
    snap["Stock"] = snap["FinCode"].map(stock_names(snap)).fillna(snap["Stock"])
    snap = split_shared_tickers(snap)
    snap["Price"] = np.where(snap["Shares"] > 0, snap["Value_Cr"] * 1e7 / snap["Shares"], np.nan)
    # one price per stock-month: median across funds (all value at the same close)
    px = snap.groupby(["Month", "FinCode"])["Price"].median()

    sm = snap[["SchemeCode", "Month"]].drop_duplicates()
    pairs = sm.merge(sm, on="SchemeCode", suffixes=("_p", ""))
    pairs = pairs[pairs["Month_p"].map(_next_month) == pairs["Month"]]
    # skip months with only a few schemes (stale data from closed/merged schemes)
    per_month = pairs.groupby("Month")["SchemeCode"].nunique()
    good = per_month[per_month >= MIN_COVERAGE * per_month.max()].index
    pairs = pairs[pairs["Month"].isin(good)]
    if pairs.empty:
        log("need two consecutive months for a scheme")
        return

    keep = ["SchemeCode", "Month", "FinCode", "Shares", "Weight_Pct", "Value_Cr"]
    s2 = snap[keep]
    cur = s2.merge(pairs[["SchemeCode", "Month"]], on=["SchemeCode", "Month"])
    prv = (s2.rename(columns={"Month": "Month_p"})
             .merge(pairs[["SchemeCode", "Month_p", "Month"]], on=["SchemeCode", "Month_p"]))
    x = cur.merge(prv.drop(columns="Month_p"), on=["SchemeCode", "Month", "FinCode"],
                  how="outer", suffixes=("", "_Prev"), indicator=True)
    x["PrevMonth"] = x["Month"].map(lambda m: (pd.Period(m, "M") - 1).strftime("%Y-%m"))
    for c in ["Shares", "Shares_Prev", "Value_Cr", "Value_Cr_Prev", "Weight_Pct", "Weight_Pct_Prev"]:
        x[c] = x[c].fillna(0)

    # split / bonus: most holders' shares jump by the same factor AND price drops by it
    both = x[(x["_merge"] == "both") & (x["Shares_Prev"] > 0)].assign(
        r=lambda d: d["Shares"] / d["Shares_Prev"])
    adj = {}
    for (m, f), g in both.groupby(["Month", "FinCode"]):
        med = g["r"].median()
        p_now, p_prev = px.get((m, f)), px.get((g["PrevMonth"].iloc[0], f))
        for k in SPLIT_FACTORS + [1 / k for k in SPLIT_FACTORS]:
            if abs(med / k - 1) < 0.03 and (abs(g["r"] / k - 1) < 0.05).mean() >= 0.6:
                if p_now and p_prev and abs((p_prev / p_now) / k - 1) < 0.25:
                    adj[(m, f)] = k
                break
    x["CorpAction"] = [adj.get((m, f), 1.0) for m, f in zip(x["Month"], x["FinCode"])]
    x["PrevShares"] = x["Shares_Prev"] * x["CorpAction"]
    x["ChangeShares"] = x["Shares"] - x["PrevShares"]
    x["ChangePct"] = np.where(x["PrevShares"] > 0, x["ChangeShares"] / x["PrevShares"] * 100, np.nan)
    price = pd.Series([px.get((m, f)) for m, f in zip(x["Month"], x["FinCode"])], index=x.index)
    price_prev = pd.Series([px.get((p, f)) for p, f in zip(x["PrevMonth"], x["FinCode"])], index=x.index)
    x["Price"] = price.fillna(price_prev / x["CorpAction"])
    x["ChangeValue_Cr"] = (x["ChangeShares"] * x["Price"] / 1e7).round(2)
    x["Action"] = np.select(
        [x["_merge"] == "left_only", x["_merge"] == "right_only",
         x["ChangePct"].abs() < HOLD_PCT, x["ChangeShares"] > 0],
        ["New", "Exit", "Hold", "Buy"], default="Sell")
    x.loc[x["Action"] == "Hold", "ChangeValue_Cr"] = 0.0

    info = snap.drop_duplicates("SchemeCode", keep="last").set_index("SchemeCode")[
        ["Scheme", "FundHouse", "Classification", "IsPassive"]]
    stock = snap.drop_duplicates("FinCode", keep="last").set_index("FinCode")[["Stock", "Ticker", "Listing", "BSE_Code"]]
    x = x.join(info, on="SchemeCode").join(stock, on="FinCode")
    # Arbitrage / long-short funds hold stocks hedged with futures: their buying
    # and selling is not a view on the stock, so "active" excludes them too.
    x["IsHedged"] = x["Classification"].fillna("").str.contains(HEDGED_RE)
    chg = x[["Month", "PrevMonth", "FundHouse", "Scheme", "SchemeCode", "Classification",
             "IsPassive", "IsHedged", "Ticker", "Stock", "Listing", "BSE_Code", "FinCode", "Action", "PrevShares", "Shares",
             "ChangeShares", "ChangePct", "ChangeValue_Cr", "Price", "Value_Cr_Prev",
             "Value_Cr", "Weight_Pct_Prev", "Weight_Pct", "CorpAction"]].rename(
        columns={"Value_Cr_Prev": "PrevValue_Cr", "Weight_Pct_Prev": "PrevWeight_Pct"})
    chg["ChangePct"] = chg["ChangePct"].round(2)
    chg["Price"] = chg["Price"].round(2)
    chg = chg.sort_values(["Month", "ChangeValue_Cr"], ascending=[False, False]).reset_index(drop=True)
    chg.to_parquet(F_CHG, index=False)
    log(f"MF_BuySell: {len(chg)} rows; {chg['Action'].value_counts().to_dict()}")

    # ---- stock-level monthly summary
    a = chg["Action"]
    active = ~chg["IsPassive"].astype(bool) & ~chg["IsHedged"].astype(bool)   # directional funds only
    g = chg.assign(
        _new=a.eq("New"), _buy=a.eq("Buy"), _sell=a.eq("Sell"), _exit=a.eq("Exit"),
        _hold=a.eq("Hold"), _holding=chg["Shares"] > 0, _held=chg["PrevShares"] > 0,
        _act_val=np.where(active, chg["ChangeValue_Cr"], 0.0),
        _act_buy=active & a.isin(["New", "Buy"]), _act_sell=active & a.isin(["Sell", "Exit"]),
    ).groupby(["Month", "FinCode"])
    st = g.agg(Ticker=("Ticker", "first"), Stock=("Stock", "first"), Listing=("Listing", "first"), BSE_Code=("BSE_Code", "first"),
               NetValue_Cr=("ChangeValue_Cr", "sum"), ActiveNetValue_Cr=("_act_val", "sum"),
               NetShares=("ChangeShares", "sum"), PrevShares=("PrevShares", "sum"),
               Shares=("Shares", "sum"), HoldValue_Cr=("Value_Cr", "sum"),
               Funds_Prev=("_held", "sum"), Funds_Holding=("_holding", "sum"),
               New=("_new", "sum"), Buy=("_buy", "sum"), Sell=("_sell", "sum"),
               Exit=("_exit", "sum"), Hold=("_hold", "sum"),
               ActiveBuyers=("_act_buy", "sum"), ActiveSellers=("_act_sell", "sum"),
               CorpAction=("CorpAction", "first")).reset_index()
    st["NetShares_Pct"] = np.where(st["PrevShares"] > 0,
                                   st["NetShares"] / st["PrevShares"] * 100, np.nan).round(2)
    for c in ["NetValue_Cr", "ActiveNetValue_Cr", "HoldValue_Cr"]:
        st[c] = st[c].round(2)
    st["Buyers"] = st["New"] + st["Buy"]
    st["Sellers"] = st["Sell"] + st["Exit"]
    st["Signal"] = np.select(
        [(st["Funds_Prev"] == 0) & (st["Funds_Holding"] > 0),
         (st["Funds_Holding"] == 0) & (st["Funds_Prev"] > 0),
         (st["NetShares"] > 0) & (st["Buyers"] > st["Sellers"]),
         (st["NetShares"] < 0) & (st["Sellers"] > st["Buyers"])],
        ["Fresh entry", "Complete exit", "Accumulation", "Distribution"], default="Mixed")
    st = st[["Month", "Ticker", "Stock", "Listing", "BSE_Code", "FinCode", "Signal", "NetValue_Cr", "ActiveNetValue_Cr",
             "NetShares", "NetShares_Pct", "Buyers", "Sellers", "ActiveBuyers", "ActiveSellers",
             "New", "Buy", "Sell", "Exit",
             "Hold", "Funds_Prev", "Funds_Holding", "PrevShares", "Shares", "HoldValue_Cr",
             "CorpAction"]]
    st = st.sort_values(["Month", "NetValue_Cr"], ascending=[False, False]).reset_index(drop=True)
    st.to_parquet(F_STOCK, index=False)
    log(f"MF_Stock_Monthly: {len(st)} rows")

    meta = {
        "updated_ist": datetime.now(IST).strftime("%Y-%m-%d %H:%M"),
        "source": "rupeevest.com Mutual Fund Portfolio Tracker",
        "schemes_by_month": snap.groupby("Month")["SchemeCode"].nunique().to_dict(),
        "schemes_compared_by_month": chg.groupby("Month")["SchemeCode"].nunique().to_dict(),
        "note": "Latest month fills in as AMCs publish (by ~10th-15th).",
    }
    with open(F_META, "w") as fh:
        json.dump(meta, fh, indent=1)
    review(snap)


# --------------------------------------------------------------------------
# Review list - which tickers may need a manual fix
# --------------------------------------------------------------------------
def review(snap: pd.DataFrame):
    """Writes MF_review.csv: stocks whose ticker may need a manual fix.

      No NSE ticker  - not matched, not clearly foreign (renamed? newly listed?)
      Fuzzy match    - matched on a similar name, not the exact one
      No price data  - ticker is not in OHLC.parquet / Yahoo_OHLC.parquet

    Only stocks funds hold >= REVIEW_MIN_CR in the latest month are listed.
    Done with one? In MF_name_map.json either fix it ("ticker": "XYZ",
    "manual": true) or accept it as is ("reviewed": true). Both drop it from
    the list. On GitHub the list also goes to the run summary, with a warning
    when something new shows up."""
    cache = json.load(open(F_NAMEMAP)) if os.path.exists(F_NAMEMAP) else {}
    cur = snap[snap["Month"] == snap["Month"].max()]
    val = cur.groupby("FinCode").agg(Stock=("Stock", "first"), Value_Cr=("Value_Cr", "sum"),
                                     Funds=("SchemeCode", "nunique"))
    priced = set()
    for name in ("OHLC.parquet", "Yahoo_OHLC.parquet"):
        path = os.path.join(HERE, name)
        if os.path.exists(path):
            priced |= set(pd.read_parquet(path, columns=["Ticker"])["Ticker"].unique())

    rows = []
    for f, r in val[val["Value_Cr"] >= REVIEW_MIN_CR].iterrows():
        c = cache.get(f, {})
        if c.get("manual") or c.get("reviewed"):
            continue
        t, listing = c.get("ticker"), c.get("listing")
        if not t and listing in ("Not listed in India", "BSE"):
            issue = ("No NSE ticker (BSE only?)" if listing == "BSE" else
                     "No NSE ticker (renamed / unlisted / foreign?)")
        elif t and c.get("method") == "fuzzy":
            issue = "Fuzzy match - check ticker"
        elif t and priced and t not in priced:
            issue = "Ticker has no price data"
        else:
            continue
        rows.append({"Issue": issue, "FinCode": f, "Stock": r["Stock"], "Ticker": t,
                     "Listing": listing, "BSE_Code": c.get("bse_code"),
                     "Value_Cr": round(r["Value_Cr"], 1), "Funds": int(r["Funds"])})
    df = pd.DataFrame(rows, columns=["Issue", "FinCode", "Stock", "Ticker", "Listing",
                                     "BSE_Code", "Value_Cr", "Funds"])
    seen = set()
    if os.path.exists(F_REVIEW):
        old = pd.read_csv(F_REVIEW, dtype=str)
        seen = set(zip(old["FinCode"], old["Issue"]))
    df["IsNew"] = [(f, i) not in seen for f, i in zip(df["FinCode"].astype(str), df["Issue"])]
    df = df.sort_values(["IsNew", "Value_Cr"], ascending=[False, False])
    df.to_csv(F_REVIEW, index=False)
    new = df[df["IsNew"]]
    log(f"MF_review.csv: {len(df)} stocks to check ({len(new)} new)")

    # GitHub Actions: table in the run summary + a warning when something is new
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a") as fh:
            fh.write(f"### MF tickers to check: {len(df)} ({len(new)} new)\n\n")
            if len(df):
                fh.write("| New | Issue | Stock | Ticker | Rs cr | Funds |\n|---|---|---|---|---|---|\n")
                for r in df.head(50).itertuples():
                    fh.write(f"| {'🆕' if r.IsNew else ''} | {r.Issue} | {r.Stock} | "
                             f"{r.Ticker or ''} | {r.Value_Cr:,.0f} | {r.Funds} |\n")
                fh.write("\nFix or accept in `MF_name_map.json` - see `MF_review.csv`.\n")
    if os.environ.get("GITHUB_ACTIONS") and len(new):
        print(f"::warning title=MF tickers to check::{len(new)} new stock(s) may need a "
              f"ticker fix - see MF_review.csv / run summary", flush=True)


# --------------------------------------------------------------------------
def main(argv):
    args = [a for a in argv[1:] if not a.startswith("--")]
    cmd = args[0] if args else "all"
    limit = int(argv[argv.index("--limit") + 1]) if "--limit" in argv else None
    workers = int(argv[argv.index("--workers") + 1]) if "--workers" in argv else WORKERS
    force = "--force" in argv
    if cmd == "build":
        build()
    elif cmd == "review":
        review(pd.read_parquet(F_SNAP))
    elif cmd in ("all", "fetch"):
        snap = fetch(force=force, limit=limit, workers=workers)
        if cmd == "all" and snap is not None and not snap.empty:
            build(snap)
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
