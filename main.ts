// Tiny spreadsheet evaluator — make.fun "Build a tiny spreadsheet" (tiny-spreadsheet-01-run-20261201).
// Implements generator/subject/SPEC.md whole: tokenizer + precedence parser (power left-assoc,
// unary sign tighter than ^, postfix %), full coercions (text/boolean/blank to number, numbers as
// fifteen-digit text, case-folded cross-type comparison), every error (#DIV/0! #VALUE! #REF! #NAME?
// #N/A #NUM!) with first-error-wins, and #CIRC! via a static reference-graph cycle check (Tarjan-free
// reachability: a formula cell is circular when it can reach itself through any ref/range it names,
// even in an argument that would never be evaluated, e.g. IF's untaken branch).
// Reads MAKEFUN_INPUT_DIR/<id>/workbook.txt, writes MAKEFUN_OUTPUT_DIR/<id>/values.txt, one line per
// formula cell. Stdlib only; a failure in one instance must not kill the rest of the set (try/catch
// around the per-instance loop), so a single bad workbook can cost at most itself.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const A = Array.isArray, F = Math.floor, T = Math.trunc;
const E = c => [c];
const fin = x => Number.isFinite(x) ? x : E('#NUM!');
const NUMRE = /^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const toNum = v => typeof v === 'number' ? v : v === null ? 0 : A(v) ? v : typeof v === 'boolean' ? (v ? 1 : 0) : (m => m ? (m[2] ? +m[1] / 100 : +m[1]) : E('#VALUE!'))(NUMRE.exec(v));
const toTxt = v => typeof v === 'string' ? v : v === null ? '' : A(v) ? v : typeof v === 'boolean' ? (v ? 'TRUE' : 'FALSE') : String(Number(v.toPrecision(15)));
const toBool = v => typeof v === 'boolean' ? v : A(v) ? v : v === null ? false : typeof v === 'number' ? v !== 0 : (u => u === 'TRUE' ? true : u === 'FALSE' ? false : E('#VALUE!'))(v.toUpperCase());
const rank = v => typeof v === 'number' ? 0 : typeof v === 'string' ? 1 : 2;
const ord = (a, b) => { if (a === null) a = typeof b === 'number' ? 0 : typeof b === 'string' ? '' : false; if (b === null) b = typeof a === 'number' ? 0 : typeof a === 'string' ? '' : false; const x = rank(a), y = rank(b); if (x !== y) return x < y ? -1 : 1; if (x === 1) { const p = a.toLowerCase(), q = b.toLowerCase(); return p < q ? -1 : p > q ? 1 : 0; } return a < b ? -1 : a > b ? 1 : 0; };
const TRE = /\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Za-z]\$?[1-9]\d{0,2}(?::\$?[A-Za-z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const toks = s => { const o = []; TRE.lastIndex = 0; let m; while (TRE.lastIndex < s.length && (m = TRE.exec(s))) { if (m[1] !== undefined) o.push([0, +m[1]]); else if (m[2] !== undefined) o.push([0, m[2].slice(1, -1).replaceAll('""', '"')]); else if (m[3] !== undefined) o.push([1, m[3].replaceAll('$', '').toUpperCase()]); else if (m[4] !== undefined) o.push([2, m[4].toUpperCase()]); else o.push([3, m[5]]); } return o; };
function parse(src) { const ts = toks(src); let i = 0;
const isOp = v => i < ts.length && ts[i][0] === 3 && ts[i][1] === v;
const eat = v => { if (isOp(v)) { i++; return true; } return false; };
const need = v => { if (!eat(v)) throw new Error('x'); };
const bin = (nx, ops) => () => { let a = nx(); while (i < ts.length && ts[i][0] === 3 && ops.includes(ts[i][1])) { const o = ts[i++][1]; a = ['B', o, a, nx()]; } return a; };
const prim = () => { const t = ts[i++]; if (!t) throw new Error('x'); if (t[0] === 0) return t[1]; if (t[0] === 1) { const p = t[1].split(':'), rc = s => [s.charCodeAt(0) - 64, +s.slice(1)], a = rc(p[0]); if (p.length < 2) return ['R', a[0], a[1]]; const b = rc(p[1]); return ['G', Math.min(a[0], b[0]), Math.min(a[1], b[1]), Math.max(a[0], b[0]), Math.max(a[1], b[1])]; } if (t[0] === 2) { if (isOp('(')) { i++; const ar = []; if (!isOp(')')) { ar.push(cmp()); while (eat(',')) ar.push(cmp()); } need(')'); return ['F', t[1], ...ar]; } return t[1] === 'TRUE' ? true : t[1] === 'FALSE' ? false : ['N', t[1]]; } if (t[1] === '(') { const e = cmp(); need(')'); return e; } throw new Error('x'); };
const un = () => (isOp('-') || isOp('+') ? ['U', ts[i++][1], un()] : prim());
const pc = () => { let a = un(); while (isOp('%')) { i++; a = ['P', a]; } return a; };
const pw = bin(pc, ['^']), pd = bin(pw, ['*', '/']), sm = bin(pd, ['+', '-']), cc = bin(sm, ['&']), cmp = bin(cc, ['=', '<>', '<', '>', '<=', '>=']);
return cmp(); }
let cells, circ;
const constOf = s => s[0] === "'" ? s.slice(1) : s === 'TRUE' ? true : s === 'FALSE' ? false : /^-?\d+(\.\d+)?$/.test(s) ? Number(s) : s;
function val(c, r) { const k = r + ':' + c, x = cells.get(k); if (!x) return null; if (!x.f) return x.v; if (circ.has(k)) return E('#CIRC!'); if (x.v === undefined) x.v = ev(x.a) ?? 0; return x.v; }
function refs(n, out) { if (!A(n)) return; if (n[0] === 'R') { const k = n[2] + ':' + n[1]; if (cells.get(k)?.f) out.push(k); return; } if (n[0] === 'G') { for (let r = n[2]; r <= n[4]; r++) for (let c = n[1]; c <= n[3]; c++) { const k = r + ':' + c; if (cells.get(k)?.f) out.push(k); } return; } for (let i = 1; i < n.length; i++) if (A(n[i])) refs(n[i], out); }
const succ = k => { const o = []; refs(cells.get(k).a, o); return o; };
function onCyc(k) { const seen = new Set([k]), st = succ(k); while (st.length) { const x = st.pop(); if (x === k) return true; if (seen.has(x)) continue; seen.add(x); for (const d of succ(x)) st.push(d); } return false; }
function ev(n) { if (!A(n)) return n; switch (n[0]) { case 'R': return val(n[1], n[2]); case 'G': return E('#VALUE!'); case 'N': return E('#NAME?'); case 'U': { const v = ev(n[2]); if (n[1] === '+') return v; const x = toNum(v); return A(x) ? x : x === 0 ? 0 : -x; } case 'P': { const x = toNum(ev(n[1])); return A(x) ? x : x / 100; } case 'F': { const f = FN[n[1]]; return f ? f(n.slice(2)) : E('#NAME?'); } case 'B': return bin(n[1], ev(n[2]), ev(n[3])); } }
function bin(op, a, b) { if (op === '&') { const s = toTxt(a); if (A(s)) return s; const t = toTxt(b); return A(t) ? t : s + t; } if (op === '=' || op === '<>' || op === '<' || op === '>' || op === '<=' || op === '>=') { if (A(a)) return a; if (A(b)) return b; const o = ord(a, b); return op === '=' ? o === 0 : op === '<>' ? o !== 0 : op === '<' ? o < 0 : op === '>' ? o > 0 : op === '<=' ? o <= 0 : o >= 0; } const x = toNum(a); if (A(x)) return x; const y = toNum(b); if (A(y)) return y; if (op === '+') return fin(x + y); if (op === '-') return fin(x - y); if (op === '*') return fin(x * y); if (op === '/') return y === 0 ? E('#DIV/0!') : fin(x / y); if (x === 0 && y === 0) return E('#NUM!'); if (x === 0 && y < 0) return E('#DIV/0!'); const p = Math.pow(x, y); return Number.isNaN(p) ? E('#NUM!') : fin(p); }
const rect = n => A(n) && n[0] === 'G' ? n : A(n) && n[0] === 'R' ? ['G', n[1], n[2], n[1], n[2]] : null;
const cellsOf = q => { const o = []; for (let r = q[2]; r <= q[4]; r++) for (let c = q[1]; c <= q[3]; c++) o.push(val(c, r)); return o; };
const whole = v => A(v) ? v : T(v);
const cnt = (a, l, h) => a.length >= l && a.length <= h;
function nums(a) { const o = []; for (const x of a) { const q = rect(x); if (q) { for (const v of cellsOf(q)) { if (A(v)) return v[0]; if (typeof v === 'number') o.push(v); } } else { const v = toNum(ev(x)); if (A(v)) return v[0]; o.push(v); } } return o; }
const sameT = (a, b) => a !== null && b !== null && !A(a) && !A(b) && rank(a) === rank(b);
function look(v, l, t) { let f = -1; for (let k = 0; k < l.length; k++) { const x = l[k]; if (!sameT(x, v)) continue; const o = ord(x, v); if (t === 0) { if (o === 0) return k; } else if (t === 1 ? o <= 0 : o >= 0) f = k; else break; } return f; }
const DV = (y, m, d) => { const t = new Date(0); t.setUTCFullYear(y, m - 1, d); return F(t.getTime() / 864e5) + 25569; };
const CD = s => { const t = new Date((s - 25569) * 864e5); return [t.getUTCFullYear(), t.getUTCMonth() + 1, t.getUTCDate()]; };
function side(a, l) { if (!cnt(a, 1, 2)) return E('#VALUE!'); const t = toTxt(ev(a[0])); if (A(t)) return t; const n = a.length === 2 ? whole(toNum(ev(a[1]))) : 1; if (A(n)) return n; if (n < 0) return E('#VALUE!'); return l ? t.slice(0, n) : n === 0 ? '' : t.slice(-n); }
function part(a, k) { if (!cnt(a, 1, 1)) return E('#VALUE!'); let n = toNum(ev(a[0])); if (A(n)) return n; n = F(n); if (n < 61 || n > 2958465) return E('#NUM!'); return CD(n)[k]; }
const ag = a => { const x = nums(a); if (typeof x === 'string') return E(x); let s = 0; for (const v of x) s += v; return [s, x.length]; };
const mm = (a, g) => { const x = nums(a); if (typeof x === 'string') return E(x); let m = x.length ? x[0] : 0; for (const v of x) if (g ? v > m : v < m) m = v; return m; };
const FN = {
SUM: a => { const r = ag(a); return r.length > 1 ? fin(r[0]) : r; },
AVERAGE: a => { const r = ag(a); return r.length < 2 ? r : r[1] ? fin(r[0] / r[1]) : E('#DIV/0!'); },
MIN: a => mm(a, 0),
MAX: a => mm(a, 1),
COUNT: a => { let n = 0; for (const x of a) { const q = rect(x); if (q) { for (const v of cellsOf(q)) if (typeof v === 'number') n++; continue; } const v = ev(x); if (typeof v === 'number') n++; else if (typeof v === 'boolean' || (typeof v === 'string' && !A(toNum(v)))) n++; } return n; },
IF: a => { if (!cnt(a, 2, 3)) return E('#VALUE!'); const c = toBool(ev(a[0])); if (A(c)) return c; return c ? ev(a[1]) : a.length === 3 ? ev(a[2]) : false; },
VLOOKUP: a => { if (!cnt(a, 3, 4)) return E('#VALUE!'); const v = ev(a[0]); if (A(v)) return v; if (v === null) return E('#N/A'); const q = rect(a[1]); if (!q) return E('#VALUE!'); const c = whole(toNum(ev(a[2]))); if (A(c)) return c; const p = a.length === 4 ? toBool(ev(a[3])) : true; if (A(p)) return p; if (c < 1) return E('#VALUE!'); if (c > q[3] - q[1] + 1) return E('#REF!'); const k = look(v, cellsOf(['G', q[1], q[2], q[1], q[4]]), p ? 1 : 0); if (k < 0) return E('#N/A'); return val(q[1] + c - 1, q[2] + k); },
INDEX: a => { if (!cnt(a, 2, 3)) return E('#VALUE!'); const q = rect(a[0]); if (!q) return E('#VALUE!'); let r = whole(toNum(ev(a[1]))); if (A(r)) return r; let c = 1; if (a.length === 3) { c = whole(toNum(ev(a[2]))); if (A(c)) return c; } else if (q[2] === q[4] && q[3] > q[1]) { c = r; r = 1; } if (r < 1 || c < 1) return E('#VALUE!'); if (r > q[4] - q[2] + 1 || c > q[3] - q[1] + 1) return E('#REF!'); return val(q[1] + c - 1, q[2] + r - 1); },
MATCH: a => { if (!cnt(a, 2, 3)) return E('#VALUE!'); const v = ev(a[0]); if (A(v)) return v; if (v === null) return E('#N/A'); const q = rect(a[1]); if (!q) return E('#VALUE!'); let t = 1; if (a.length === 3) { t = whole(toNum(ev(a[2]))); if (A(t)) return t; t = Math.sign(t); } if (q[2] !== q[4] && q[1] !== q[3]) return E('#N/A'); const k = look(v, cellsOf(q), t); return k < 0 ? E('#N/A') : k + 1; },
CONCAT: a => { let s = ''; for (const x of a) { const q = rect(x); for (const v of q ? cellsOf(q) : [ev(x)]) { const t = toTxt(v); if (A(t)) return t; s += t; } } return s; },
LEFT: a => side(a, 1),
RIGHT: a => side(a, 0),
LEN: a => { if (!cnt(a, 1, 1)) return E('#VALUE!'); const t = toTxt(ev(a[0])); return A(t) ? t : t.length; },
DATE: a => { if (!cnt(a, 3, 3)) return E('#VALUE!'); const p = []; for (const x of a) { const v = whole(toNum(ev(x))); if (A(v)) return v; p.push(v); } const y = p[0], m = p[1], d = p[2]; if (y < 1900 || y > 9999) return E('#NUM!'); const mo = y * 12 + (m - 1), yy = F(mo / 12), s = DV(yy, mo - yy * 12 + 1, 1) + (d - 1); if (!Number.isFinite(s) || s < 61 || s > 2958465) return E('#NUM!'); return s; },
YEAR: a => part(a, 0),
MONTH: a => part(a, 1),
DAY: a => part(a, 2),
};
const fmt = v => A(v) ? v[0] : typeof v === 'boolean' ? (v ? 'TRUE' : 'FALSE') : typeof v === 'string' ? JSON.stringify(v) : v === null ? '0' : String(v === 0 ? 0 : v);
for (const id of readdirSync(I).sort()) { try { const ls = readFileSync(join(I, id, 'workbook.txt'), 'utf8').split('\n'); cells = new Map(); const fl = []; for (const ln of ls) { if (!ln) continue; const t = ln.indexOf('\t'), rf = ln.slice(0, t), c = rf.charCodeAt(0) - 64, r = +rf.slice(1), ct = ln.slice(t + 1), f = ct[0] === '='; cells.set(r + ':' + c, { f, a: f ? parse(ct.slice(1)) : null, v: f ? undefined : constOf(ct) }); if (f) fl.push([rf, c, r]); } circ = new Set(fl.map(([rf, c, r]) => r + ':' + c).filter(onCyc)); const out = fl.map(([rf, c, r]) => rf + '\t' + fmt(val(c, r))); mkdirSync(join(O, id), { recursive: true }); writeFileSync(join(O, id, 'values.txt'), out.length ? out.join('\n') + '\n' : ''); } catch { try { mkdirSync(join(O, id), { recursive: true }); writeFileSync(join(O, id, 'values.txt'), ''); } catch {} } }
