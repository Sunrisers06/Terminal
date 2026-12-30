/* SundarX Terminal: opens without internet.
   index.html ("OFFLINE COPY") saves the app, its data and the data reader in the
   cache below. Here: internet first, the saved copy when there is none. */
const CACHE = 'sx-offline-v1', STATE = '_offline_state.json';
const SCOPE = new URL('./', self.location.href);
let downUntil = 0;                                   // no internet a moment ago: do not wait for it again

self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('activate', e => e.waitUntil(self.clients.claim()));

self.addEventListener('fetch', e => {
    const req = e.request;
    if (req.method !== 'GET') return;
    const u = new URL(req.url);
    if (/\/Terminal\/main\/sundarx-aladdin\.png$/.test(u.pathname)) return e.respondWith(savedFirst(req, new URL('sundarx-aladdin.png', SCOPE).href));
    if (u.origin !== SCOPE.origin || !u.pathname.startsWith(SCOPE.pathname) || u.searchParams.has('_sync')) return;
    const name = u.pathname.slice(SCOPE.pathname.length) || 'index.html';
    if (/^(duckdb|offline)\//.test(name)) return e.respondWith(savedFirst(req, u.href));
    if (/^[\w.-]+\.(parquet|json|html|png)$/.test(name)) e.respondWith(netFirst(e, req, new URL(name, SCOPE).href));
});

async function savedFirst(req, key) {
    const hit = await (await caches.open(CACHE)).match(key);
    return hit || fetch(req);
}

async function netFirst(e, req, key) {
    const cache = await caches.open(CACHE);
    const old = async () => { const r = await cache.match(key); return r && mark(cache, r); };
    if (Date.now() < downUntil) { const r = await old(); if (r) return r; }
    const net = fetch(req);
    let r = null;
    try {
        r = await Promise.race([net, new Promise(ok => setTimeout(ok, 8000, null))]);
    } catch (_) { }
    if (!r) {
        const s = await old();
        if (!s) return net;
        net.catch(() => { });
        downUntil = Date.now() + 20000;
        return s;
    }
    if (r.status === 200) {
        const copy = r.clone(), h = new Headers({ 'content-type': r.headers.get('content-type') || '', 'x-sx-at': String(Date.now()) });
        e.waitUntil(cache.put(key, new Response(copy.body, { headers: h })).catch(() => { }));
        return r;
    }
    return (r.status >= 500 && await old()) || r;
}

// A saved copy tells the page how old it is
async function mark(cache, r) {
    let at = +r.headers.get('x-sx-at') || 0;
    try { at = Math.max(at, (await (await cache.match(new URL(STATE, SCOPE).href)).json()).checked || 0); } catch (_) { }
    const h = new Headers(r.headers);
    h.set('x-sx-saved', String(at));
    return new Response(r.body, { headers: h });
}
