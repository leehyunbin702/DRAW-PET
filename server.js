'use strict';
// 드로우펫 서버 — the game page, and the rooms its live battles meet in. No packages needed:  node server.js
//
// The rooms work like the page's own room on claude.ai: everyone in a room sees everyone's presence (one small object each
// keeps current). The lobby is the room everyone shares; a named room ("dp-…") holds one match. A connection that drops is
// kept as "away" for a while, so a phone that slips into the background and comes back is still in its match, with what it
// had said still there for the other side to read.
//
// Settings (environment):  PORT (8080) · HOST (0.0.0.0) · DP_PAGE (the game file, if not index.html beside this one) · DP_ORIGINS (pages on other sites that may use these rooms,
// comma separated, e.g. https://my-site.com; empty: any) · DP_TEST=1 (test hooks: /__t?do=kick|freeze|lag|state)
const http = require('http'), fs = require('fs'), path = require('path'), crypto = require('crypto'), zlib = require('zlib');

const PORT = +process.env.PORT || 8080, HOST = process.env.HOST || '0.0.0.0', DIR = __dirname, TEST = process.env.DP_TEST === '1';
const ORIGINS = (process.env.DP_ORIGINS || '').split(',').map(s => s.trim().replace(/\/+$/, '')).filter(Boolean);
const LIMIT = { msg: 64 * 1024, pres: 8 * 1024, rooms: 16, perRoom: 6, lobbyShow: 200, perIp: 64, rate: 60, burst: 200, backlog: 2 * 1024 * 1024 };
// how long someone who dropped stays in a room (the lobby forgets quickly; a match waits), and when a page counts as gone quiet
const KEEP = { lobby: 10000, room: 150000 }, QUIET = 9000, DEAD = 45000;
const GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
const now = () => Date.now();
const log = (...a) => { if (!process.env.DP_QUIET) console.log(new Date().toISOString().slice(11, 19), ...a); };

// ---------------- the page ----------------
const PAGES = { '/': 'index.html', '/index.html': 'index.html' }, PAGE = process.env.DP_PAGE || '';   // DP_PAGE: the game file somewhere else (tests)
const cache = new Map();
function page(name) {
  const file = PAGE && name === 'index.html' ? path.resolve(PAGE) : path.join(DIR, name); let st; try { st = fs.statSync(file); } catch (e) { return null; }
  const c = cache.get(name); if (c && c.mtime === st.mtimeMs && c.size === st.size) return c;
  const raw = fs.readFileSync(file), gz = zlib.gzipSync(raw, { level: 9 }), etag = '"' + crypto.createHash('sha1').update(raw).digest('base64').slice(0, 20) + '"';
  const v = { raw, gz, etag, mtime: st.mtimeMs, size: st.size }; cache.set(name, v); return v;
}
function serve(req, res) {
  const u = new URL(req.url, 'http://x');
  if (u.pathname === '/favicon.ico') { res.writeHead(204, { 'cache-control': 'max-age=86400' }); res.end(); return; }
  if (u.pathname === '/health') { res.writeHead(200, { 'content-type': 'text/plain; charset=utf-8', 'cache-control': 'no-store' }); res.end('ok'); return; }
  if (TEST && u.pathname === '/__t') return testHook(u, res);
  const name = PAGES[u.pathname];
  if (!name || (req.method !== 'GET' && req.method !== 'HEAD')) { res.writeHead(404, { 'content-type': 'text/plain; charset=utf-8' }); res.end('없는 페이지예요'); return; }
  const p = page(name); if (!p) { res.writeHead(500, { 'content-type': 'text/plain; charset=utf-8' }); res.end('index.html 파일이 server.js 옆에 있어야 해요'); return; }
  const head = { 'content-type': 'text/html; charset=utf-8', 'cache-control': 'no-cache', etag: p.etag, 'x-content-type-options': 'nosniff', vary: 'accept-encoding' };
  if (req.headers['if-none-match'] === p.etag) { res.writeHead(304, head); res.end(); return; }
  const gz = /\bgzip\b/.test(req.headers['accept-encoding'] || ''), body = gz ? p.gz : p.raw;
  if (gz) head['content-encoding'] = 'gzip'; head['content-length'] = body.length;
  res.writeHead(200, head); res.end(req.method === 'HEAD' ? undefined : body);
}

// ---------------- one connection: WebSocket frames by hand (RFC 6455, text only) ----------------
const conns = new Map(), byIp = new Map(), keys = new Map();   // id → Conn (the page that said hello with that id) · id → [its secret, last seen]
let lag = { base: 0, jit: 0 };
class Pipe {   // things done in order after a delay (tests: a slow network); without a delay, done at once
  constructor() { this.q = []; this.last = 0; this.t = null; }
  push(fn, extra = 0) {
    const d = lag.base + Math.random() * lag.jit + extra;
    if (d <= 0 && !this.q.length) { fn(); return; }
    const due = Math.max(this.last, now() + d); this.last = due; this.q.push([due, fn]); this.arm();
  }
  arm() { if (this.t || !this.q.length) return; this.t = setTimeout(() => { this.t = null; const n = now(); while (this.q.length && this.q[0][0] <= n) { const [, fn] = this.q.shift(); try { fn(); } catch (e) { log('pipe', e); } } this.arm(); }, Math.max(0, this.q[0][0] - now())); }
  hold(ms) { this.last = Math.max(this.last, now() + ms); }
}
class Conn {
  constructor(sock, ip) {
    this.sock = sock; this.ip = ip; this.buf = null; this.frag = null; this.id = ''; this.open = true; this.seen = now(); this.page = now();
    this.tokens = LIMIT.burst; this.tokT = now(); this.drops = 0; this.rooms = new Set(); this.out = new Pipe(); this.inn = new Pipe(); this.frozen = 0;
  }
  feed(d) {
    if (!this.open) return;
    this.buf = this.buf && this.buf.length ? Buffer.concat([this.buf, d]) : d;
    for (;;) {
      const b = this.buf; if (!b || b.length < 2) return;
      const fin = b[0] & 0x80, op = b[0] & 0x0f; let len = b[1] & 0x7f, off = 2;
      if (!(b[1] & 0x80)) return this.kill(1002, 'unmasked');
      if (len === 126) { if (b.length < 4) return; len = b.readUInt16BE(2); off = 4; }
      else if (len === 127) { if (b.length < 10) return; if (b.readUInt32BE(2)) return this.kill(1009, 'big'); len = b.readUInt32BE(6); off = 10; }
      if (len > LIMIT.msg) return this.kill(1009, 'big');
      if (b.length < off + 4 + len) return;
      const mk = [b[off], b[off + 1], b[off + 2], b[off + 3]], data = Buffer.allocUnsafe(len);
      for (let i = 0, j = off + 4; i < len; i++, j++) data[i] = b[j] ^ mk[i & 3];
      this.buf = b.length > off + 4 + len ? b.subarray(off + 4 + len) : null;
      this.seen = now();
      if (op === 0x8) { this.close(1000); return; }
      if (op === 0x9) { this.frame(0xA, data); continue; }
      if (op === 0xA) continue;
      if (op === 0x0) {
        if (!this.frag) return this.kill(1002, 'stray continuation');
        this.frag.parts.push(data); this.frag.size += len; if (this.frag.size > LIMIT.msg) return this.kill(1009, 'big');
        if (fin) { const f = this.frag; this.frag = null; if (f.op === 0x1) this.text(Buffer.concat(f.parts).toString('utf8')); }
        continue;
      }
      if (op === 0x1 || op === 0x2) { if (this.frag) return this.kill(1002, 'interleaved'); if (!fin) { this.frag = { op, parts: [data], size: len }; continue; } if (op === 0x1) this.text(data.toString('utf8')); continue; }
      return this.kill(1002, 'opcode');
    }
  }
  text(s) {
    // a small budget per page: plenty for a game, too little to flood a room
    const t = now(); this.tokens = Math.min(LIMIT.burst, this.tokens + (t - this.tokT) / 1000 * LIMIT.rate); this.tokT = t;
    if (this.tokens < 1) { if (++this.drops > 2000) this.kill(1008, 'flood'); return; }
    this.tokens--;
    let m; try { m = JSON.parse(s); } catch (e) { return; }
    if (!m || typeof m !== 'object' || typeof m.t !== 'string') return;
    this.inn.push(() => { if (this.open) handle(this, m); }, this.frozenFor());
  }
  frozenFor() { return Math.max(0, this.frozen - now()); }
  frame(op, payload) {
    if (!this.open) return; const len = payload.length; let h;
    if (len < 126) h = Buffer.from([0x80 | op, len]);
    else if (len < 65536) { h = Buffer.alloc(4); h[0] = 0x80 | op; h[1] = 126; h.writeUInt16BE(len, 2); }
    else { h = Buffer.alloc(10); h[0] = 0x80 | op; h[1] = 127; h.writeUInt32BE(0, 2); h.writeUInt32BE(len, 6); }
    if (this.sock.writableLength > LIMIT.backlog) return this.kill(1008, 'slow reader');
    try { this.sock.write(len < 4096 ? Buffer.concat([h, payload]) : h); if (len >= 4096) this.sock.write(payload); } catch (e) { this.gone(); }
  }
  send(o) { if (!this.open) return; const p = Buffer.from(JSON.stringify(o), 'utf8'); this.out.push(() => this.frame(0x1, p), this.frozenFor()); }
  close(code) { if (!this.open) return; const p = Buffer.alloc(2); p.writeUInt16BE(code || 1000, 0); this.frame(0x8, p); this.open = false; try { this.sock.end(); } catch (e) {} setTimeout(() => { try { this.sock.destroy(); } catch (e) {} }, 2000); this.gone(); }
  kill(code, why) { if (why) log('drop', this.id || this.ip, why); this.close(code); }
  gone() {
    if (this.dead) return; this.dead = true; this.open = false;
    const n = (byIp.get(this.ip) || 1) - 1; if (n > 0) byIp.set(this.ip, n); else byIp.delete(this.ip);
    if (this.id && conns.get(this.id) === this) { conns.delete(this.id); for (const r of this.rooms) away(r, this.id, true); }
  }
}

// ---------------- rooms ----------------
const rooms = new Map();   // name → { name, lobby, members: Map(id → { id, p, conn, away, awayAt, at }) }
const LOBBY = 'lobby', NAME = /^[a-z0-9][a-z0-9_.-]{0,47}$/, ID = /^[a-z0-9]{8,24}$/;
const plain = v => !!v && typeof v === 'object' && !Array.isArray(v);
function roomOf(name, make) { let r = rooms.get(name); if (!r && make) { r = { name, lobby: name === LOBBY, members: new Map() }; rooms.set(name, r); } return r; }
function others(r, id, msg) { for (const m of r.members.values()) if (m.id !== id && m.conn && m.conn.open) m.conn.send(msg); }
const view = m => ({ id: m.id, p: m.p, a: m.away ? 1 : 0 });
function away(name, id, on) {
  const r = roomOf(name); if (!r) return; const m = r.members.get(id); if (!m) return;
  if (on) { if (m.away) return; m.away = true; m.awayAt = now(); m.conn = null; }
  else { if (!m.away) return; m.away = false; m.awayAt = 0; }
  others(r, id, { t: 'aw', r: name, id, a: on ? 1 : 0 });
}
function drop(r, id) { if (!r.members.delete(id)) return; others(r, id, { t: 'gone', r: r.name, id }); if (!r.members.size) rooms.delete(r.name); }
function sizeOk(p) { return Buffer.byteLength(JSON.stringify(p), 'utf8') <= LIMIT.pres; }
function merge(base, patch) { const out = { ...base }; for (const k of Object.keys(patch)) { if (k === '__proto__' || k === 'constructor' || k === 'prototype') continue; if (patch[k] === null) delete out[k]; else out[k] = patch[k]; } return out; }

function handle(c, m) {
  if (m.t === 'ping') { c.page = now(); unquiet(c); c.send({ t: 'pong', c: m.c, s: now() }); return; }
  if (m.t === 'hello') {
    // a page names itself, with a secret only it knows: the same page coming back gets its name (and its rooms) back; nobody
    // else can take that name over
    const key = typeof m.key === 'string' && /^[a-z0-9]{12,40}$/.test(m.key) ? m.key : '';
    let id = typeof m.id === 'string' && ID.test(m.id) ? m.id : '';
    const k = id && keys.get(id); if (!id || !key || (k && k[0] !== key)) id = crypto.randomBytes(8).toString('hex');
    keys.set(id, [key, now()]);
    const old = conns.get(id); if (old && old !== c) { old.id = ''; old.kill(4000, 'replaced'); }
    if (c.id && c.id !== id) return;   // one name per connection
    c.id = id; conns.set(id, c); c.page = now(); c.send({ t: 'hi', id, s: now() }); return;
  }
  if (!c.id) return;
  c.page = now(); unquiet(c);
  const name = typeof m.r === 'string' ? m.r : '';
  if (name !== LOBBY && !NAME.test(name)) { c.send({ t: 'err', r: name, why: 'name' }); return; }
  if (m.t === 'join') {
    const r = roomOf(name, false) || null, mem = r && r.members.get(c.id);
    if (!mem) {
      if (c.rooms.size >= LIMIT.rooms && !c.rooms.has(name)) { c.send({ t: 'err', r: name, why: 'limit' }); return; }
      if (r && !r.lobby && r.members.size >= LIMIT.perRoom) { c.send({ t: 'err', r: name, why: 'full' }); return; }
    }
    const p = plain(m.p) ? m.p : {}; if (!sizeOk(p)) { c.send({ t: 'err', r: name, why: 'size' }); return; }
    const room = roomOf(name, true); let me = room.members.get(c.id);
    if (me) { me.conn = c; me.p = p; me.at = now(); if (me.away) { me.away = false; me.awayAt = 0; } }
    else { me = { id: c.id, p, conn: c, away: false, awayAt: 0, at: now() }; room.members.set(c.id, me); }
    c.rooms.add(name);
    let list = [...room.members.values()].filter(x => x.id !== c.id);
    if (room.lobby && list.length > LIMIT.lobbyShow) list = list.sort((a, b) => b.at - a.at).slice(0, LIMIT.lobbyShow);
    c.send({ t: 'room', r: name, peers: list.map(view) });
    others(room, c.id, { t: 'up', r: name, id: c.id, p, a: 0 });
    return;
  }
  const room = roomOf(name), me = room && room.members.get(c.id);
  if (m.t === 'set') {
    if (!me) { if (c.rooms.has(name)) c.send({ t: 'err', r: name, why: 'gone' }); return; }   // dropped while quiet too long: come in again
    if (!plain(m.p)) return;
    const next = merge(me.p, m.p); if (!sizeOk(next)) { c.send({ t: 'err', r: name, why: 'size' }); return; }
    me.p = next; me.at = now(); me.conn = c; if (me.away) away(name, c.id, false);
    others(room, c.id, { t: 'pt', r: name, id: c.id, p: m.p });
    return;
  }
  if (m.t === 'leave') { c.rooms.delete(name); if (room) drop(room, c.id); return; }
}
// a page that has said nothing for a while (frozen in the background, or cut off) is shown as away; it comes back by speaking
function unquiet(c) {
  if (!c.quiet) return; c.quiet = false;
  for (const r of c.rooms) { const room = roomOf(r); if (room && room.members.has(c.id)) away(r, c.id, false); else c.send({ t: 'err', r, why: 'gone' }); }
}
setInterval(() => {
  const t = now();
  for (const c of conns.values()) {
    if (!c.quiet && t - c.page > QUIET) { c.quiet = true; for (const r of c.rooms) { const room = roomOf(r), m = room && room.members.get(c.id); if (m && !m.away) { m.away = true; m.awayAt = t; others(room, c.id, { t: 'aw', r, id: c.id, a: 1 }); } } }
    if (t - c.seen > DEAD) c.kill(1001, 'silent');
    else if (t - c.seen > 15000) c.frame(0x9, Buffer.alloc(0));   // the browser answers this by itself, even when the page is busy
  }
  for (const r of [...rooms.values()]) for (const m of [...r.members.values()]) if (m.away && t - m.awayAt > (r.lobby ? KEEP.lobby : KEEP.room)) drop(r, m.id);
  if (keys.size > 1000 || t % 60000 < 1000) for (const [id, k] of keys) { const c = conns.get(id); if (c) k[1] = t; else if (t - k[1] > 15 * 60000) keys.delete(id); }
}, 1000).unref();

// ---------------- the door ----------------
function originOk(o) { if (!ORIGINS.length || !o) return true; return ORIGINS.includes(String(o).replace(/\/+$/, '')); }
function upgrade(req, sock, head) {
  const u = new URL(req.url, 'http://x'), key = req.headers['sec-websocket-key'];
  if (u.pathname !== '/dp-ws' || !key || String(req.headers.upgrade || '').toLowerCase() !== 'websocket' || !originOk(req.headers.origin)) { sock.end('HTTP/1.1 400 Bad Request\r\nConnection: close\r\n\r\n'); return; }
  const ip = String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
  if ((byIp.get(ip) || 0) >= LIMIT.perIp) { sock.end('HTTP/1.1 429 Too Many Requests\r\nConnection: close\r\n\r\n'); return; }
  byIp.set(ip, (byIp.get(ip) || 0) + 1);
  const acc = crypto.createHash('sha1').update(key + GUID).digest('base64');
  sock.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + acc + '\r\n\r\n');
  sock.setNoDelay(true); sock.setKeepAlive(true, 20000); sock.setTimeout(0);
  const c = new Conn(sock, ip);
  sock.on('data', d => c.feed(d)); sock.on('close', () => c.gone()); sock.on('error', () => { try { sock.destroy(); } catch (e) {} c.gone(); });
  if (head && head.length) c.feed(head);
}

// ---------------- tests only ----------------
function testHook(u, res) {
  const q = Object.fromEntries(u.searchParams), c = q.id ? conns.get(q.id) : null, out = o => { res.writeHead(200, { 'content-type': 'application/json' }); res.end(JSON.stringify(o)); };
  if (q.do === 'kick') { if (c) { c.sock.destroy(); c.gone(); } return out({ ok: !!c }); }        // the network is gone, no goodbye
  if (q.do === 'freeze') { if (c) { const ms = +q.ms || 5000; c.frozen = now() + ms; c.out.hold(ms); c.inn.hold(ms); } return out({ ok: !!c }); }   // nothing moves either way for a while
  if (q.do === 'lag') { lag = { base: +q.ms || 0, jit: +q.jit || 0 }; return out({ ok: true, lag }); }
  if (q.do === 'state') return out({ conns: [...conns.keys()], rooms: [...rooms.values()].map(r => ({ name: r.name, members: [...r.members.values()].map(m => ({ id: m.id, away: m.away, keys: Object.keys(m.p) })) })) });
  out({ ok: false });
}

const server = http.createServer(serve);
server.on('upgrade', upgrade);
server.on('clientError', (e, sock) => { try { sock.end('HTTP/1.1 400 Bad Request\r\n\r\n'); } catch (er) {} });
server.listen(PORT, HOST, () => log(`드로우펫 서버: http://localhost:${PORT}  (방 주소 /dp-ws${TEST ? ' · 시험 모드' : ''})`));
for (const s of ['SIGINT', 'SIGTERM']) process.on(s, () => { for (const c of conns.values()) c.close(1001); server.close(); setTimeout(() => process.exit(0), 300).unref(); });
