// Puzzle core: generator + solver. Works in browser and node.
function rng(seed) {
  return function () {
    seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
function shuffle(a, r) {
  for (let i = a.length - 1; i > 0; i--) {
    const j = Math.floor(r() * (i + 1));
    [a[i], a[j]] = [a[j], a[i]];
  }
  return a;
}
function nbrs(i, n) {
  const r = Math.floor(i / n), c = i % n, out = [];
  if (r > 0) out.push(i - n);
  if (r < n - 1) out.push(i + n);
  if (c > 0) out.push(i - 1);
  if (c < n - 1) out.push(i + 1);
  return out;
}
// one piece per row & column, no two touching (incl. diagonally)
function randomSolution(n, r) {
  const sol = [], used = new Set();
  (function go(row) {
    if (row === n) return true;
    for (const c of shuffle([...Array(n).keys()], r)) {
      if (used.has(c) || (row > 0 && Math.abs(c - sol[row - 1]) < 2)) continue;
      used.add(c); sol[row] = c;
      if (go(row + 1)) return true;
      used.delete(c);
    }
    return false;
  })(0);
  return sol;
}
function growRegions(n, sol, r) {
  const reg = Array(n * n).fill(-1);
  sol.forEach((c, row) => (reg[row * n + c] = row));
  let left = n * n - n;
  while (left) {
    const k = Math.floor(r() * n), front = [];
    for (let i = 0; i < n * n; i++)
      if (reg[i] === k) for (const j of nbrs(i, n)) if (reg[j] === -1) front.push(j);
    if (!front.length) continue;
    reg[front[Math.floor(r() * front.length)]] = k;
    left--;
  }
  return reg;
}
function countSolutions(n, reg, limit = 2) {
  let count = 0;
  const colUsed = Array(n).fill(false), regUsed = Array(n).fill(false);
  (function go(row, prev) {
    if (row === n) { count++; return; }
    for (let c = 0; c < n && count < limit; c++) {
      const g = reg[row * n + c];
      if (colUsed[c] || regUsed[g] || (row && Math.abs(c - prev) < 2)) continue;
      colUsed[c] = regUsed[g] = true;
      go(row + 1, c);
      colUsed[c] = regUsed[g] = false;
    }
  })(0, -9);
  return count;
}
// first solution that differs from sol, or null
function findAlt(n, reg, sol) {
  const cur = [], colUsed = Array(n).fill(false), regUsed = Array(n).fill(false);
  let found = null;
  (function go(row, prev) {
    if (found) return;
    if (row === n) { if (cur.some((c, i) => c !== sol[i])) found = cur.slice(); return; }
    for (let c = 0; c < n && !found; c++) {
      const g = reg[row * n + c];
      if (colUsed[c] || regUsed[g] || (row && Math.abs(c - prev) < 2)) continue;
      colUsed[c] = regUsed[g] = true; cur[row] = c;
      go(row + 1, c);
      colUsed[c] = regUsed[g] = false;
    }
  })(0, -9);
  return found;
}
function connectedWithout(n, reg, g, skip) {
  const cells = [];
  for (let i = 0; i < n * n; i++) if (reg[i] === g && i !== skip) cells.push(i);
  const seen = new Set([cells[0]]), stack = [cells[0]];
  while (stack.length) for (const j of nbrs(stack.pop(), n)) if (j !== skip && reg[j] === g && !seen.has(j)) { seen.add(j); stack.push(j); }
  return seen.size === cells.length;
}
// grow random regions, then break every alternate solution by moving one of its cells to a neighbour region
function generate(n, seed) {
  const r = rng(seed);
  for (let tries = 1; ; tries++) {
    const sol = randomSolution(n, r), reg = growRegions(n, sol, r);
    const solCells = new Set(sol.map((c, row) => row * n + c));
    for (let step = 0; step < n * n * 4; step++) {
      const alt = findAlt(n, reg, sol);
      if (!alt) return { n, reg, sol, tries };
      let moved = false;
      for (const i of shuffle(alt.map((c, row) => row * n + c).filter((i) => !solCells.has(i)), r)) {
        const opts = nbrs(i, n).filter((j) => reg[j] !== reg[i]);
        if (!opts.length || !connectedWithout(n, reg, reg[i], i)) continue;
        reg[i] = reg[opts[Math.floor(r() * opts.length)]];
        moved = true; break;
      }
      if (!moved) break;
    }
  }
}
// returns set of cell indices that break a rule
function conflicts(n, reg, pieces) {
  const bad = new Set(), list = [...pieces];
  for (let a = 0; a < list.length; a++)
    for (let b = a + 1; b < list.length; b++) {
      const i = list[a], j = list[b];
      const ri = Math.floor(i / n), ci = i % n, rj = Math.floor(j / n), cj = j % n;
      if (ri === rj || ci === cj || reg[i] === reg[j] || (Math.abs(ri - rj) < 2 && Math.abs(ci - cj) < 2)) {
        bad.add(i); bad.add(j);
      }
    }
  return bad;
}
function isSolved(n, reg, pieces) {
  return pieces.size === n && conflicts(n, reg, pieces).size === 0;
}
if (typeof module !== 'undefined') module.exports = { rng, generate, countSolutions, conflicts, isSolved };

// ---------- human-style logic solver: rates difficulty and explains hints ----------
// tiers: 1 single spot left, 2 a unit locked into a line/region, 3 a cell that would empty a unit, 4 groups of units sharing lines
const KINDS = ['row', 'col', 'reg'];
function sees(n, reg, i, j) {
  const ri = Math.floor(i / n), ci = i % n, rj = Math.floor(j / n), cj = j % n;
  return ri === rj || ci === cj || reg[i] === reg[j] || (Math.abs(ri - rj) < 2 && Math.abs(ci - cj) < 2);
}
function makeUnits(n, reg) {
  const U = { row: [], col: [], reg: [] };
  for (let k = 0; k < n; k++) { U.row.push({ k: 'row', i: k, c: [] }); U.col.push({ k: 'col', i: k, c: [] }); U.reg.push({ k: 'reg', i: k, c: [] }); }
  for (let i = 0; i < n * n; i++) { U.row[Math.floor(i / n)].c.push(i); U.col[i % n].c.push(i); U.reg[reg[i]].c.push(i); }
  U.all = [...U.row, ...U.col, ...U.reg];
  U.key = { row: (i) => Math.floor(i / n), col: (i) => i % n, reg: (i) => reg[i] };
  return U;
}
// st: 0 open, 1 ruled out, 2 star
function placeStar(n, reg, st, i) {
  st[i] = 2;
  for (let j = 0; j < n * n; j++) if (j !== i && st[j] === 0 && sees(n, reg, i, j)) st[j] = 1;
}
function combos(arr, k, start = 0, cur = [], out = []) {
  if (cur.length === k) { out.push(cur.slice()); return out; }
  for (let x = start; x < arr.length; x++) { cur.push(arr[x]); combos(arr, k, x + 1, cur, out); cur.pop(); }
  return out;
}
function nextStep(n, reg, U, st) {
  const open = (u) => u.c.filter((i) => st[i] === 0);
  const done = (u) => u.c.some((i) => st[i] === 2);
  const live = U.all.filter((u) => !done(u));
  for (const u of live) { const o = open(u); if (o.length === 1) return { tier: 1, kind: 'single', unit: u, place: o[0], focus: u.c }; }
  for (const u of live) {
    const o = open(u); if (!o.length) continue;
    for (const k of KINDS) {
      if (k === u.k) continue;
      const key = U.key[k](o[0]);
      if (!o.every((i) => U.key[k](i) === key)) continue;
      const v = U[k][key], el = open(v).filter((i) => !o.includes(i));
      if (el.length) return { tier: 2, kind: 'lock', unit: u, into: v, elim: el, focus: o };
    }
  }
  for (let c = 0; c < n * n; c++) {
    if (st[c] !== 0) continue;
    for (const u of live) {
      if (u.c.includes(c)) continue;
      const o = open(u);
      if (o.length && o.every((i) => sees(n, reg, c, i))) return { tier: 3, kind: 'kill', cell: c, unit: u, elim: [c], focus: o };
    }
  }
  for (let size = 2; size <= Math.min(4, n - 2); size++)
    for (const a of KINDS) for (const b of KINDS) {
      if (a === b) continue;
      const pool = U[a].filter((u) => !done(u) && open(u).length);
      if (pool.length <= size) continue;
      for (const group of combos(pool, size)) {
        const keys = new Set();
        for (const u of group) for (const i of open(u)) keys.add(U.key[b](i));
        if (keys.size !== size) continue;
        const inGroup = new Set(group.flatMap((u) => u.c));
        const el = [...keys].flatMap((key) => open(U[b][key])).filter((i) => !inGroup.has(i));
        if (el.length) return { tier: 4, kind: 'group', units: group, into: [...keys].map((key) => U[b][key]), elim: el, focus: group.flatMap(open) };
      }
    }
  return null;
}
function applyStep(n, reg, st, s) {
  if (s.place != null) placeStar(n, reg, st, s.place);
  if (s.elim) for (const i of s.elim) if (st[i] === 0) st[i] = 1;
}
function rate(n, reg) {
  const U = makeUnits(n, reg), st = new Int8Array(n * n), counts = [0, 0, 0, 0, 0];
  let stars = 0, maxTier = 0, steps = 0;
  for (;;) {
    const s = nextStep(n, reg, U, st);
    if (!s) break;
    applyStep(n, reg, st, s); steps++;
    counts[s.tier]++; maxTier = Math.max(maxTier, s.tier);
    if (s.place != null) stars++;
    if (stars === n) break;
  }
  return { solved: stars === n, maxTier, counts, steps };
}
// a uniquely solvable board whose hardest needed step is between lo and hi
function makePuzzle(n, seed, lo, hi, minHard = 0) {
  const r = rng(seed);
  let fallback = null;
  for (let t = 0; ; t++) {
    const p = generate(n, Math.floor(r() * 2147483647));
    const rt = rate(n, p.reg);
    if (!rt.solved) continue;
    p.rating = rt;
    if (rt.maxTier >= lo && rt.maxTier <= hi && rt.counts[hi] >= minHard) return p;
    if (rt.maxTier <= hi && (!fallback || rt.maxTier > fallback.rating.maxTier)) fallback = p;
    if (t >= 40 && fallback) return fallback;
  }
}
if (typeof module !== 'undefined') Object.assign(module.exports, { sees, makeUnits, placeStar, nextStep, applyStep, rate, makePuzzle });

// ---------- 100,000 levels: size grows first, then the reasoning needed ----------
const MAX_LEVEL = 100000;
const LEVEL_BANDS = [
  [10, 5, 1, 1], [30, 5, 1, 2], [60, 6, 1, 2], [120, 6, 2, 3], [250, 7, 2, 3], [500, 7, 3, 3],
  [1000, 8, 2, 3], [2000, 8, 3, 4], [4000, 9, 3, 3], [8000, 9, 3, 4], [15000, 10, 3, 3], [40000, 10, 3, 4], [MAX_LEVEL, 10, 4, 4],
];
function levelSpec(L) {
  const [, n, lo, hi] = LEVEL_BANDS.find((b) => L <= b[0]);
  return { n, lo, hi, minHard: L > 70000 ? 2 : L > 40000 ? 1 : 0 };
}
function levelPuzzle(L) {
  const s = levelSpec(L), p = makePuzzle(s.n, L * 7919 + 13, s.lo, s.hi, s.minHard);
  p.seed = L; p.level = L;
  return p;
}
if (typeof module !== 'undefined') Object.assign(module.exports, { MAX_LEVEL, levelSpec, levelPuzzle });
