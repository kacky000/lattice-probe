// Nonogram solver. One routine solves a line: it weighs every arrangement of the line's blocks (by the crossing
// lines' messages, or evenly), settles the cells every arrangement fills or leaves empty, and gives each other cell
// its share of filled arrangements. Lines are solved to a fixed point; then (1) belief propagation between rows and
// columns ranks the cells, the 8 surest are set at a time, and a contradiction backtracks (10 backtracks at most);
// (2) if that fails, depth-first search with full probing: every cell on a changed line is tried both ways, a
// contradiction forces the other value, cells both tries agree on are set, and the branch cell is the one whose
// weaker try settles the most. Work is counted in line solves, never by the clock, so two runs write the same
// bytes; one budget is shared across the set.
const I = process.argv[2] || '/input', O = process.argv[3] || '/output';
let W, H, N, B, C, P, S, work, cap, bts, stamp = 0;
const V = new Int8Array(80), EC = new Int32Array(81), F = new Float64Array(81 * 40), R = new Float64Array(82 * 40),
  A0 = new Float64Array(81), PP = new Float64Array(81), FL = new Float64Array(82), CN = new Int32Array(82),
  INQ = new Uint8Array(160), MK = new Int32Array(5000), VA = new Uint8Array(5000);

// Line l of grid g (0 unknown, 1 filled, 2 empty), unknown cells weighted by pr (share filled) or evenly. Settled
// cells are set and pushed to ch; 0 on contradiction. With out, each open cell's message (its share of filled
// arrangements with its own prior divided out) is written there. P[l][j] is the fewest cells that hold the first
// j blocks and S[l][j] the fewest that hold blocks j and after, so each position only visits the blocks it can.
function line(g, l, ch, pr, out) {
  const c = C[l], b = B[l], n = c.length, k = b.length, K = k + 1, mp = P[l], ms = S[l];
  PP[0] = 1;
  for (let i = 0; i < n; i++) {
    const x = (V[i] = g[c[i]]), p = x ? +(x == 1) : pr ? pr[c[i]] : 0.5;
    EC[i + 1] = EC[i] + (x == 2);
    A0[i] = 1 - p;
    PP[i + 1] = PP[i] * (x == 2 ? 1 : p);
  }
  F.fill(0, 0, (n + 1) * K); R.fill(0, 0, (n + 2) * K);
  F[0] = 1;
  let lo = 0, hi = 0;
  for (let i = 1; i <= n; i++) {
    while (hi < k && mp[hi + 1] <= i) hi++;
    while (ms[lo] > n - i) lo++;
    for (let j = lo; j <= hi; j++) {
      let x = A0[i - 1] * F[(i - 1) * K + j];
      if (j) {
        const s = i - b[j - 1];
        if (EC[i] == EC[s]) x += (PP[i] / PP[s]) * (s ? A0[s - 1] * F[(s - 1) * K + j - 1] : +(j == 1));
      }
      F[i * K + j] = x;
    }
  }
  const Z = F[n * K + k];
  if (!Z) return 0;
  R[n * K + k] = 1;
  lo = hi = k;
  for (let i = n - 1; i >= 0; i--) {
    while (lo > 0 && ms[lo - 1] <= n - i) lo--;
    while (mp[hi] > i) hi--;
    for (let j = lo; j <= hi; j++) {
      let x = A0[i] * R[(i + 1) * K + j];
      if (j < k) {
        const t = i + b[j];
        if (EC[t] == EC[i]) x += (PP[t] / PP[i]) * (t < n ? A0[t] * R[(t + 1) * K + j + 1] : +(j == k - 1));
      }
      R[i * K + j] = x;
    }
  }
  FL.fill(0, 0, n + 1); CN.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++)
    for (let s = j ? mp[j] + 1 : 0, se = n - ms[j]; s <= se; s++) {
      const t = s + b[j];
      if (EC[t] != EC[s]) continue;
      const w = (s ? A0[s - 1] * F[(s - 1) * K + j] : +(j == 0)) * (t < n ? A0[t] * R[(t + 1) * K + j + 1] : +(j == k - 1));
      if (w) { FL[s] += w * (PP[t] / PP[s]); FL[t] -= w * (PP[t] / PP[s]); CN[s]++; CN[t]--; }
    }
  lo = hi = 0;
  for (let i = 0, a = 0, m = 0; i < n; i++) {
    a += FL[i]; m += CN[i];
    while (hi < k && mp[hi + 1] <= i) hi++;
    while (ms[lo] > n - i) lo++;
    if (V[i]) continue;
    let e = 0;
    for (let j = lo; j <= hi && !e; j++) e = F[i * K + j] * R[(i + 1) * K + j] > 0;
    if (!e) { g[c[i]] = 1; ch.push(c[i]); }
    else if (!m) { g[c[i]] = 2; ch.push(c[i]); }
    else if (out) {
      const q = Math.min(Math.max(a / Z, 0), 1), p = pr[c[i]], u = q * (1 - p), d = (1 - q) * p;
      out[c[i]] = Math.min(Math.max(u / (u + d), 0.01), 0.99);
    }
  }
  return 1;
}

// One sweep: rows from the columns' messages, then columns from the rows'.
function sweep(g, mr, mc) {
  for (let l = 0; l < H; l++) line(g, l, [], mc, mr);
  for (let l = H; l < H + W; l++) line(g, l, [], mr, mc);
  work += H + W;
}
const belief = (mr, mc, p) => { const x = mr[p] * mc[p], y = (1 - mr[p]) * (1 - mc[p]); return [x / (x + y), x > y ? 1 : 2]; };

const lines = p => [(p / W) | 0, H + p % W];

// Solve the lines in q and every line they change, to a fixed point; cells set are pushed to tr. 0 on contradiction.
function prop(g, q, tr = []) {
  const ch = [];
  for (const l of q) INQ[l] = 1;
  while (q.length) {
    const l = q.pop(); INQ[l] = 0; work++;
    ch.length = 0;
    const ok = line(g, l, ch);
    tr.push(...ch);
    if (!ok) { for (const o of q) INQ[o] = 0; return 0; }
    for (const p of ch) {
      const o = l < H ? H + p % W : (p / W) | 0;
      if (!INQ[o]) { INQ[o] = 1; q.push(o); }
    }
  }
  return 1;
}
const tryv = (g, p, v, tr) => { g[p] = v; tr.push(p); return prop(g, lines(p), tr); };
const undo = (g, tr) => { for (const p of tr) g[p] = 0; tr.length = 0; };

// Probe every unknown cell on the lines marked in dl, until nothing changes; 0 on contradiction. sc gets each
// probed cell's score: the cells its weaker try settles, and a thousandth of the stronger's.
function probe(g, sc, dl) {
  const ta = [], tb = [];
  for (let more = 1; more;) {
    more = 0;
    const nd = new Uint8Array(H + W), mark = t => { for (const q of t) nd[(q / W) | 0] = nd[H + q % W] = 1; };
    for (let p = 0; p < N; p++) if (!g[p] && (dl[(p / W) | 0] || dl[H + p % W])) {
      const oa = tryv(g, p, 1, ta);
      stamp++;
      for (const q of ta) { MK[q] = stamp; VA[q] = g[q]; }
      const na = ta.length;
      undo(g, ta);
      const ob = tryv(g, p, 2, tb);
      if (!oa && !ob) { undo(g, tb); return 0; }
      if (!ob) { undo(g, tb); tryv(g, p, 1, ta); mark(ta); ta.length = 0; more = 1; continue; }
      if (!oa) { mark(tb); tb.length = 0; more = 1; continue; }
      const same = tb.filter(q => MK[q] == stamp && VA[q] == g[q]), vals = same.map(q => g[q]);
      sc[p] = Math.min(na, tb.length) + 1e-3 * Math.max(na, tb.length);
      undo(g, tb);
      if (same.length) {
        more = 1;
        const ls = [];
        same.forEach((q, i) => { g[q] = vals[i]; ls.push(...lines(q)); });
        if (!prop(g, ls, same)) return 0;
        mark(same);
      }
    }
    dl = nd;
  }
  return 1;
}

// (1) Belief-guided decimation: qu holds the cells still to set from the last sweep's 8 surest.
function decimate(g, mr, mc, qu) {
  if (!qu.length) {
    sweep(g, mr, mc);
    const bel = [];
    for (let p = 0; p < N; p++) if (!g[p]) bel.push([Math.abs(belief(mr, mc, p)[0] - 0.5), p]);
    if (!bel.length) return g;
    bel.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
    qu = bel.slice(0, 8).map(e => e[1]);
  }
  const i = qu.findIndex(p => !g[p]);
  if (i < 0) return decimate(g, mr, mc, []);
  const p = qu[i], v = belief(mr, mc, p)[1];
  for (const val of [v, 3 - v]) {
    const h = g.slice(); h[p] = val;
    if (prop(h, lines(p))) { const s = decimate(h, mr.slice(), mc.slice(), qu.slice(i + 1)); if (s) return s; }
    if (work > cap || ++bts > 10) return null;
  }
  return null;
}

// (2) Search with full probing; dl marks the lines changed since the parent's probe.
function search(g, mr, mc, sc, dl) {
  if (!probe(g, sc, dl)) return null;
  sweep(g, mr, mc);
  let p = -1;
  for (let i = 0; i < N; i++) if (!g[i] && (p < 0 || sc[i] > sc[p])) p = i;
  if (p < 0) return g;
  const v = belief(mr, mc, p)[1];
  for (const val of [v, 3 - v]) {
    const h = g.slice(), t = [];
    if (tryv(h, p, val, t)) {
      const d = new Uint8Array(H + W);
      for (const q of t) d[(q / W) | 0] = d[H + q % W] = 1;
      const s = search(h, mr.slice(), mc.slice(), sc.slice(), d);
      if (s) return s;
    }
    if (work > cap) return null;
  }
  return null;
}

const { readdirSync, readFileSync, mkdirSync, writeFileSync } = fs, BUDGET = +(process.env.BUDGET || 1.6e6);
const ids = readdirSync(I).sort();
let spent = 0;
ids.forEach((id, n) => {
  const t = readFileSync(I + '/' + id + '/puzzle.txt', 'utf8').trim().split('\n');
  [W, H] = t[0].split(' ').map(Number); N = W * H;
  B = t.slice(1, 1 + H + W).map(s => s.trim() == '0' ? [] : s.trim().split(' ').map(Number));
  C = [];
  for (let y = 0; y < H; y++) C.push(Array.from({ length: W }, (_, x) => y * W + x));
  for (let x = 0; x < W; x++) C.push(Array.from({ length: H }, (_, y) => y * W + x));
  P = B.map(b => { const a = [0]; b.forEach((v, j) => a.push(a[j] + v + (j > 0))); a.push(1e9); return a; });
  S = B.map(b => { const a = [0]; for (let j = b.length - 1; j >= 0; j--) a.unshift(b[j] + (a.length > 1 ? 1 + a[0] : 0)); return a; });
  const half = () => new Float64Array(N).fill(0.5);
  work = 0; bts = 0;
  const left = BUDGET - spent;
  cap = Math.min(3e5, left);
  const g = new Uint8Array(N);
  prop(g, [...Array(H + W).keys()]);
  let s = decimate(g, half(), half(), []);
  if (!s) {
    cap = work + Math.max(0, (left - work) / (ids.length - n));
    s = search(g, half(), half(), new Float64Array(N), new Uint8Array(H + W).fill(1)) || g;
  }
  spent += work;
  let out = '';
  for (let y = 0; y < H; y++) { for (let x = 0; x < W; x++) out += s[y * W + x] == 1 ? '#' : '.'; out += '\n'; }
  mkdirSync(O + '/' + id, { recursive: true });
  writeFileSync(O + '/' + id + '/solution.txt', out);
  if (process.env.LOG) console.error(id, W, H, work, spent);
});
