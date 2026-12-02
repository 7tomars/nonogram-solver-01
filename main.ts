// Nonogram solver: exact line propagation (DP, reused scratch buffers) +
// probing at every search node + DFS branching on whole-line placements.
// One file, Node builtins only, fully deterministic: every budget counts work
// (line solves / search nodes), never the wall clock. No randomness, no Date.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Deterministic work budgets, per puzzle (counted in line solves / DFS nodes).
let workLimit = 500000; // set per puzzle in solvePuzzle
const WORK_LIMIT_SMALL = 500000;
const WORK_LIMIT_BIG = 120000; // puzzles with more than 3000 cells
const BRANCH_CAP = 400; // max placements of a branch line; above it, cell-branch

// Scratch reused by every solveLine call (single-threaded; no reentrancy).
const MAXL = 256;
const S = {
  fwd: new Uint8Array((MAXL + 1) * (MAXL + 1)),
  bwd: new Uint8Array((MAXL + 1) * (MAXL + 2)),
  emptyBefore: new Int32Array(MAXL + 1),
  filledBefore: new Int32Array(MAXL + 1),
  canEmpty: new Uint8Array(MAXL),
  fillMark: new Int32Array(MAXL + 1),
  cnt: new Uint32Array((MAXL + 1) * (MAXL + 1)),
};
const BUF = {
  rowBuf: new Int8Array(MAXL),
  rowOut: new Int8Array(MAXL),
  colBuf: new Int8Array(MAXL),
  colOut: new Int8Array(MAXL),
};

function parsePuzzle(text) {
  const lines = text.trimEnd().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

// Solve one line exactly: write into `out` the cells every placement consistent
// with `clue` agrees on (FILLED / EMPTY / UNKNOWN). Return false on contradiction.
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const { fwd, bwd, emptyBefore, filledBefore, canEmpty, fillMark } = S;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  // fwd[j*(L+1)+i]: blocks 0..j-1 fit inside [0,i).
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0; // j blocks never fit in an empty prefix
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  // bwd[j*(L+2)+i]: blocks j..k-1 fit inside [i,L).
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = 0; j < k; j++) { bwd[j * W2 + L] = 0; bwd[j * W2 + L + 1] = 0; } // blocks never fit past the end
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  for (let c = 0; c < L; c++) {
    canEmpty[c] = 0;
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canEmpty[c] = 1; break; }
    }
  }
  for (let c = 0; c <= L; c++) fillMark[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// Propagate to a fixed point. Returns 'solved' | 'stuck' | 'contradiction'.
// `work` counts line solves; stops (as 'stuck') past workLimit.
// Dirty sets are consumed (entries cleared); null means "all dirty".
// `changed` (optional array) collects the indices of cells changed here.
function propagate(p, grid, work, workLimit, rowDirtyIn = null, colDirtyIn = null, changed = null) {
  const { width: W, height: H, rows, cols } = p;
  const rowDirty = rowDirtyIn ?? new Uint8Array(H).fill(1);
  const colDirty = colDirtyIn ?? new Uint8Array(W).fill(1);
  const { rowBuf, rowOut, colBuf, colOut } = BUF;
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) { rowBuf[x] = grid[y * W + x]; if (rowBuf[x] === UNKNOWN) unk++; }
      if (unk === 0) continue;
      if (++work.n > workLimit) return 'stuck';
      if (!solveLine(rowBuf.subarray(0, W), rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          if (changed) changed.push(y * W + x);
          colDirty[x] = 1; more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { colBuf[y] = grid[y * W + x]; if (colBuf[y] === UNKNOWN) unk++; }
      if (unk === 0) continue;
      if (++work.n > workLimit) return 'stuck';
      if (!solveLine(colBuf.subarray(0, H), cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          if (changed) changed.push(y * W + x);
          rowDirty[y] = 1; more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(p, grid) ? 'solved' : 'contradiction';
}

function verify(p, grid) {
  const { width: W, height: H, rows, cols } = p;
  const lineClue = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

// Probing on a propagated grid: try each unknown cell both ways with
// incremental propagation; a value that contradicts is ruled out, cells both
// trials agree on are kept. Bounded by probeCap line solves for this call
// (deductions made so far are kept). Returns 'solved' | 'stuck' | 'contradiction'.
// Agreed cells are compared only over cells the trials actually changed.
function probe(p, grid, work, workLimit, probeCap) {
  const { width: W, height: H } = p;
  const startWork = work.n;
  const dirtyR = new Uint8Array(H);
  const dirtyC = new Uint8Array(W);
  const markDirty = (cell) => { dirtyR[(cell / W) | 0] = 1; dirtyC[cell % W] = 1; };
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (work.n - startWork > probeCap || work.n > workLimit) return 'stuck';
      const cr = (cell / W) | 0;
      const cc = cell % W;
      let contra = 0;
      const agreed = [];
      let solvedGrid = null;
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[cell] = v;
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        dr[cr] = 1;
        dc[cc] = 1;
        const ch = [];
        const s = propagate(p, g, work, workLimit, dr, dc, ch);
        if (s === 'solved') { solvedGrid = g; break; }
        if (s === 'contradiction') contra |= v === FILLED ? 1 : 2;
        else agreed.push({ grid: g, changed: ch });
      }
      if (solvedGrid) { grid.set(solvedGrid); return 'solved'; }
      if (contra === 3) return 'contradiction';
      if (contra === 1) { grid[cell] = EMPTY; markDirty(cell); moved = true; }
      else if (contra === 2) { grid[cell] = FILLED; markDirty(cell); moved = true; }
      else if (agreed.length === 2) {
        const seen = new Set();
        for (const a of agreed) for (const i of a.changed) seen.add(i);
        for (const i of seen) {
          if (grid[i] === UNKNOWN && agreed[0].grid[i] !== UNKNOWN && agreed[0].grid[i] === agreed[1].grid[i]) {
            grid[i] = agreed[0].grid[i];
            markDirty(i);
            moved = true;
          }
        }
      }
      if (moved) {
        const s = propagate(p, grid, work, workLimit, dirtyR, dirtyC);
        dirtyR.fill(0);
        dirtyC.fill(0);
        if (s !== 'stuck') return s;
      }
    }
  }
  return 'stuck';
}

// Settle one search node: propagate, then probe only when it can pay off:
// at the root, or once the grid has become tight enough for trials to bite.
function settle(p, grid, work, rowDirty, colDirty, depth) {
  let s = propagate(p, grid, work, workLimit, rowDirty, colDirty);
  if (s !== 'stuck') return s;
  let unk = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unk++;
  // Full probing pays at the root (it can collapse a medium puzzle outright)
  // and on tight grids; on loose deeper nodes it burns the budget for
  // almost no deductions, so there the cheap DFS nodes do the work instead.
  if (depth === 0 || unk < 1000) return probe(p, grid, work, workLimit, workLimit);
  return 'stuck';
}

const COUNT_CAP = 1000000;

// Number of placements of `clue` consistent with `line` (saturating at cap).
function countPlacements(line, clue) {
  const L = line.length;
  const k = clue.length;
  const { cnt, emptyBefore, filledBefore } = S;
  for (let i = 0; i < L; i++) {
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) cnt[j * W1] = 0; // j blocks never fit in an empty prefix
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let v = line[i - 1] !== FILLED ? cnt[j * W1 + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        let add = 0;
        if (j === 1) add = cnt[s];
        else if (s >= 1 && line[s - 1] !== FILLED) add = cnt[(j - 1) * W1 + s - 1];
        v += add;
      }
      cnt[j * W1 + i] = v > COUNT_CAP ? COUNT_CAP : v;
    }
  }
  return cnt[k * W1 + L];
}

// All placements of `clue` consistent with `line`, each a full line array.
function enumPlacements(line, clue) {
  const L = line.length;
  const k = clue.length;
  const out = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const rec = (j, pos) => {
    if (j === k) {
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    let rest = 0;
    for (let t = j + 1; t < k; t++) rest += clue[t] + 1;
    for (let s = pos; s + len + rest <= L; s++) {
      if (s > pos && line[s - 1] === FILLED) break;
      let bad = false;
      for (let i = pos; i < s; i++) if (line[i] === FILLED) { bad = true; break; }
      if (bad) break;
      for (let i = s; i < s + len; i++) if (line[i] === EMPTY) { bad = true; break; }
      if (bad) continue;
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      rec(j + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      if (line[s] === FILLED) break;
    }
  };
  rec(0, 0);
  return out;
}

// The line (row or column) with the fewest placements (>1), counted over all
// lines with unknown cells; its placements if few enough to branch on.
function chooseLineBranch(p, grid) {
  const { width: W, height: H, rows, cols } = p;
  let best = null;
  const consider = (isRow, idx, line, clue) => {
    let unk = 0;
    for (let i = 0; i < line.length; i++) if (line[i] === UNKNOWN) unk++;
    if (unk === 0) return;
    const n = countPlacements(line, clue);
    if (n <= 1) return; // 1 placement: propagation would have fixed it
    if (!best || n < best.count) best = { isRow, idx, count: n, line: line.slice(), clue };
  };
  const rowBuf = BUF.rowBuf;
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
    consider(true, y, rowBuf.subarray(0, W), rows[y]);
  }
  const colBuf = BUF.colBuf;
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
    consider(false, x, colBuf.subarray(0, H), cols[x]);
  }
  if (!best) return null;
  best.placements = best.count <= BRANCH_CAP ? enumPlacements(best.line, best.clue) : null;
  return best;
}

// Deterministic PRNG (xoshiro128**, fixed seed per attempt) for restart
// placement shuffling. Same seed -> same order on every run: no clock,
// no environment, outputs stay byte-identical.
function makeRng(seed) {
  let a = (seed ^ 0x9e3779b9) >>> 0;
  let b = (seed * 2654435761 + 0x85ebca6b) >>> 0;
  let c = (seed ^ 0x27d4eb2f) >>> 0;
  let d = (seed * 40503 + 0x165667b1) >>> 0;
  if ((a | b | c | d) === 0) a = 1;
  const rotl = (x, k) => (x << k) | (x >>> (32 - k));
  return () => {
    const r = (Math.imul(rotl(Math.imul(b, 5), 7), 9)) >>> 0;
    const t = b << 9;
    const nc = c ^ a;
    const nd = d ^ b;
    const nb = b ^ nc;
    const na = a ^ nd;
    a = na; b = nb; c = nc ^ t; d = rotl(nd, 11);
    return r / 4294967296;
  };
}

function shuffleInPlace(xs, rng) {
  for (let i = xs.length - 1; i > 0; i--) {
    const j = (rng() * (i + 1)) | 0;
    const t = xs[i];
    xs[i] = xs[j];
    xs[j] = t;
  }
  return xs;
}

// First unknown cell of the row/column with fewest unknowns.
function branchCell(p, grid) {
  const { width: W, height: H } = p;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  return best;
}

function solvePuzzle(p) {
  // Big loose grids cannot be cracked by probing+DFS inside any affordable
  // budget, so they get a small lottery budget; the 60 s wall is shared by
  // the whole set, and a runaway big puzzle would zero the entire entry.
  workLimit = p.width * p.height > 3000 ? WORK_LIMIT_BIG : WORK_LIMIT_SMALL;
  const grid = new Int8Array(p.width * p.height);
  const work = { n: 0 };
  // Root settle once (deterministic); every restart resumes from this grid.
  const rootStatus = settle(p, grid, work, null, null, 0);
  if (rootStatus === 'solved') return grid;
  if (rootStatus === 'contradiction') return grid; // cannot happen: a solution exists
  // Attempts: 0 runs placements in enumerated order (proven fast on easy
  // puzzles); later attempts shuffle placement order with a fixed-seed PRNG
  // and restart with a growing node budget. All deterministic.
  const NODE_LIMITS = [2000, 8000, 32000, 128000, 512000];
  let nodes = 0;
  let nodeLimit = NODE_LIMITS[0];
  let stop = null; // 'work' | 'restart' | null
  const dfs = (g, rowDirty, colDirty, depth, attempt, settled = false) => {
    if (stop) return null;
    if (++nodes > nodeLimit) { stop = 'restart'; return null; }
    if (work.n > workLimit) { stop = 'work'; return null; }
    const s = settled ? 'stuck' : settle(p, g, work, rowDirty, colDirty, depth);
    if (s === 'solved') return g;
    if (s === 'contradiction') return null;
    const branch = chooseLineBranch(p, g);
    if (!branch) return null;
    const { width: W, height: H } = p;
    if (branch.placements) {
      let pls;
      if (attempt === 0) {
        // Consensus order: try first the placements closest to the
        // majority pattern of this line (the "typical" solution is the
        // quickest to find when many solutions exist). Stable on ties.
        const L = branch.placements[0].length;
        const cntF = new Int32Array(L);
        for (const pl of branch.placements) for (let i = 0; i < L; i++) if (pl[i] === FILLED) cntF[i]++;
        const cons = new Int8Array(L);
        for (let i = 0; i < L; i++) cons[i] = cntF[i] * 2 > branch.placements.length ? FILLED : EMPTY;
        const scored = branch.placements.map((pl, i) => {
          let s = 0;
          for (let j = 0; j < L; j++) if (pl[j] === cons[j]) s++;
          return [pl, i, s];
        });
        scored.sort((a, b) => b[2] - a[2] || a[1] - b[1]);
        pls = scored.map((x) => x[0]);
      } else {
        pls = shuffleInPlace(branch.placements.slice(), makeRng(0x51d15ea5 + attempt * 97));
      }
      for (const pl of pls) {
        const g2 = g.slice();
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        if (branch.isRow) {
          dr[branch.idx] = 1;
          for (let x = 0; x < W; x++) {
            if (g2[branch.idx * W + x] !== pl[x]) { g2[branch.idx * W + x] = pl[x]; dc[x] = 1; }
          }
        } else {
          dc[branch.idx] = 1;
          for (let y = 0; y < H; y++) {
            if (g2[y * W + branch.idx] !== pl[y]) { g2[y * W + branch.idx] = pl[y]; dr[y] = 1; }
          }
        }
        const r = dfs(g2, dr, dc, depth + 1, attempt);
        if (r) return r;
        if (stop) return null;
      }
      return null;
    }
    const cell = branchCell(p, g);
    const cr = (cell / p.width) | 0;
    const cc = cell % p.width;
    const swap = attempt > 0 && (((attempt * 2654435761 + cell * 40503) >>> 0) % 2 === 1);
    const order = swap ? [EMPTY, FILLED] : [FILLED, EMPTY];
    for (const v of order) {
      const g2 = g.slice();
      g2[cell] = v;
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      dr[cr] = 1;
      dc[cc] = 1;
      const r = dfs(g2, dr, dc, depth + 1, attempt);
      if (r) return r;
      if (stop) return null;
    }
    return null;
  };
  for (let attempt = 0; attempt < NODE_LIMITS.length; attempt++) {
    nodes = 0;
    nodeLimit = NODE_LIMITS[attempt];
    stop = null;
    const found = dfs(grid.slice(), null, null, 0, attempt, true);
    if (found) return found;
    if (stop === 'work' || work.n > workLimit) break;
    if (stop !== 'restart') break; // tree exhausted without a solution: nothing more to try
  }
  return grid; // budget exhausted: best-effort grid (unknowns as empty)
}

function gridText(p, grid) {
  const lines = [];
  for (let y = 0; y < p.height; y++) {
    let s = '';
    for (let x = 0; x < p.width; x++) s += grid[y * p.width + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

for (const id of readdirSync(I).sort()) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(p);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, grid));
}
