// Nonogram solver: full constraint-propagation line solver (DP over block
// placements, exact forced cells) + backtracking search with
// most-constrained-line ordering and forward checking. Work-budgeted by
// search nodes only — never reads the wall clock, so two runs are
// byte-identical. Answers every puzzle in a set, always writing a
// valid-format grid, even a best-effort one, for every instance.
import { mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Cell states: 0 unknown, 1 empty, 2 filled.
const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;

// Work budgets (nodes of search). Deterministic: no clock is ever read.
// Work budgets (nodes of search + probe trials). Deterministic: no clock
// is ever read. The 60-70 tier is so loose that propagation gives almost
// no signal, so large puzzles get a smaller cap: they are not winnable by
// search, and the budget is better spent making sure the solvable tiers
// finish well inside the 60 s wall.
const NODES_SMALL = 25000;
const NODES_BIG = 8000;
const NODES_TOTAL = 70000;
let nodesCap = NODES_SMALL;

let nodesUsed = 0;
let nodesTotal = 0;

// ---------------------------------------------------------------- puzzle io

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const first = lines[0].split(' ');
  const width = Number(first[0]);
  const height = Number(first[1]);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function gridText(width, height, grid) {
  const out = [];
  for (let y = 0; y < height; y++) {
    let s = '';
    for (let x = 0; x < width; x++) s += grid[y * width + x] === FILLED ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------- line solver
//
// For one line (length n, clue blocks b[0..k-1]) and current known cells,
// compute the forced state of every cell: FILLED if filled in every
// consistent placement, EMPTY if empty in every consistent placement,
// UNKNOWN otherwise. Returns false when no placement is consistent.
// Uses prefix/suffix DP, so it is exact without enumerating placements.

// Scratch buffers reused across line solves (max line 70, max blocks ~40).
const SCRATCH_W = 41;
const scratchPre = new Uint8Array(71 * SCRATCH_W);
const scratchSuf = new Uint8Array(71 * SCRATCH_W);
const scratchEmptyPref = new Int32Array(71);
const scratchDiff = new Int32Array(71);
const scratchCanFill = new Uint8Array(70);

function lineSolve(cells, clue, forced) {
  const n = cells.length;
  const k = clue.length;
  const W = k + 1;
  const pre = scratchPre;
  const suf = scratchSuf;
  const emptyPref = scratchEmptyPref;
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
  // Block [s, e) is placeable iff it holds no known-empty cell.
  const blockOk = (s, e) => emptyPref[e] - emptyPref[s] === 0;
  pre[0] = 1;
  for (let j = 1; j <= k; j++) pre[j] = 0;
  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      let ok = 0;
      if (cells[i - 1] !== FILLED && pre[(i - 1) * W + j]) ok = 1;
      if (j > 0) {
        const b = clue[j - 1];
        const s = i - b;
        if (s >= 0 && blockOk(s, i)) {
          if (s === 0) {
            if (j === 1) ok = 1;
          } else if (cells[s - 1] !== FILLED && pre[(s - 1) * W + (j - 1)]) {
            ok = 1;
          }
        }
      }
      pre[i * W + j] = ok;
    }
  }
  if (!pre[n * W + k]) return false;
  suf[n * W] = 1;
  for (let j = 1; j <= k; j++) suf[n * W + j] = 0;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = 0; j <= k; j++) {
      let ok = 0;
      if (cells[i] !== FILLED && suf[(i + 1) * W + j]) ok = 1;
      if (j > 0) {
        const b = clue[k - j];
        const e = i + b;
        if (e <= n && blockOk(i, e)) {
          if (e === n) {
            if (j === 1) ok = 1;
          } else if (cells[e] !== FILLED && suf[(e + 1) * W + (j - 1)]) {
            ok = 1;
          }
        }
      }
      suf[i * W + j] = ok;
    }
  }
  // canFill per cell via a difference array over feasible block placements.
  const canFill = scratchCanFill;
  canFill.fill(0, 0, n);
  const diff = scratchDiff;
  diff.fill(0, 0, n + 1);
  for (let m = 0; m < k; m++) {
    const b = clue[m];
    for (let s = 0; s + b <= n; s++) {
      const e = s + b;
      if (!blockOk(s, e)) continue;
      let beforeOk = 0;
      if (s === 0) beforeOk = m === 0 ? 1 : 0;
      else if (cells[s - 1] !== FILLED && pre[(s - 1) * W + m]) beforeOk = 1;
      if (!beforeOk) continue;
      let afterOk = 0;
      if (e === n) afterOk = m === k - 1 ? 1 : 0;
      else if (cells[e] !== FILLED && suf[(e + 1) * W + (k - 1 - m)]) afterOk = 1;
      if (!afterOk) continue;
      diff[s] += 1;
      diff[e] -= 1;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    canFill[p] = run > 0 ? 1 : 0;
  }
  for (let p = 0; p < n; p++) {
    let canEmpty = 0;
    // A known-filled cell can never be empty: the pre/suf combination
    // below only constrains the cells either side of p, not p itself.
    if (cells[p] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (pre[p * W + j] && suf[(p + 1) * W + (k - j)]) { canEmpty = 1; break; }
      }
    }
    if (!canEmpty && !canFill[p]) return false;
    forced[p] = !canEmpty ? FILLED : (!canFill[p] ? EMPTY : UNKNOWN);
  }
  return true;
}

// ---------------------------------------------------------------- propagation

// Propagate forced cells row<->column until fixpoint. grid is mutated.
// seedRows/seedCols are the lines to start from (null = every line, used
// for the first sweep); a child of the search seeds only the lines crossing
// the cells its branch just set, since the parent was already at fixpoint.
// Returns 1 solved, 0 stuck with unknowns left, -1 contradiction.
function propagate(width, height, rows, cols, grid, seedRows, seedCols) {
  const rowQ = [];
  const colQ = [];
  const rowIn = new Uint8Array(height);
  const colIn = new Uint8Array(width);
  const seed = (list, all, q, mark) => {
    if (list === null) {
      for (let i = 0; i < all; i++) { q.push(i); mark[i] = 1; }
    } else {
      for (const i of list) {
        if (!mark[i]) { q.push(i); mark[i] = 1; }
      }
    }
  };
  seed(seedRows, height, rowQ, rowIn);
  seed(seedCols, width, colQ, colIn);
  const rowLine = new Int8Array(width);
  const colLine = new Int8Array(height);
  const forced = new Int8Array(Math.max(width, height));
  let qi = 0;
  let qj = 0;
  // Interleave row and column queues by draining whichever has entries.
  while (qi < rowQ.length || qj < colQ.length) {
    while (qi < rowQ.length) {
      const y = rowQ[qi++];
      rowIn[y] = 0;
      for (let x = 0; x < width; x++) rowLine[x] = grid[y * width + x];
      if (!lineSolve(rowLine, rows[y], forced)) return -1;
      for (let x = 0; x < width; x++) {
        const f = forced[x];
        if (f !== UNKNOWN && grid[y * width + x] === UNKNOWN) {
          grid[y * width + x] = f;
          if (!colIn[x]) { colQ.push(x); colIn[x] = 1; }
        }
      }
    }
    while (qj < colQ.length) {
      const x = colQ[qj++];
      colIn[x] = 0;
      for (let y = 0; y < height; y++) colLine[y] = grid[y * width + x];
      if (!lineSolve(colLine, cols[x], forced)) return -1;
      for (let y = 0; y < height; y++) {
        const f = forced[y];
        if (f !== UNKNOWN && grid[y * width + x] === UNKNOWN) {
          grid[y * width + x] = f;
          if (!rowIn[y]) { rowQ.push(y); rowIn[y] = 1; }
        }
      }
    }
  }
  for (let i = 0; i < width * height; i++) {
    if (grid[i] === UNKNOWN) return 0;
  }
  return 1;
}

// ---------------------------------------------------------------- search

// Enumerate placements of one line consistent with known cells, as arrays of
// cell states. Stops early once more than `cap` placements exist.
function enumPlacements(n, clue, known, cap) {
  const out = [];
  const cur = new Int8Array(n).fill(EMPTY);
  let over = false;
  function rec(block, pos) {
    if (over) return;
    if (block === clue.length) {
      out.push(cur.slice());
      if (out.length > cap) over = true;
      return;
    }
    // Minimum cells the remaining blocks need from pos.
    let need = 0;
    for (let b = block; b < clue.length; b++) need += clue[b] + 1;
    need -= 1;
    for (let s = pos; s + need <= n; s++) {
      const b = clue[block];
      let ok = 1;
      for (let p = s; p < s + b; p++) {
        if (known[p] === EMPTY) { ok = 0; break; }
      }
      if (!ok) {
        // A known-empty cell inside the block: a later start may skip past
        // it, so keep scanning.
        continue;
      }
      // Cells before the block, from pos to s-1, must be empty-able.
      let preOk = 1;
      for (let p = pos; p < s; p++) {
        if (known[p] === FILLED) { preOk = 0; break; }
      }
      if (!preOk) break;
      // The cell just before the block (if any, and after pos) must be empty.
      if (s > 0 && s > pos && known[s - 1] === FILLED) continue;
      // The separator cell just after the block must be empty-able when
      // more blocks follow.
      if (block < clue.length - 1 && known[s + b] === FILLED) continue;
      for (let p = s; p < s + b; p++) cur[p] = FILLED;
      // Separator after the block.
      const next = s + b + 1;
      if (block === clue.length - 1) {
        // Trailing cells must be empty-able.
        let tailOk = 1;
        for (let p = s + b; p < n; p++) {
          if (known[p] === FILLED) { tailOk = 0; break; }
        }
        if (tailOk) {
          out.push(cur.slice());
          if (out.length > cap) { over = true; return; }
        }
      } else {
        rec(block + 1, next);
        if (over) return;
      }
      for (let p = s; p < s + b; p++) cur[p] = EMPTY;
    }
  }
  rec(0, 0);
  return over ? null : out;
}

// Pick the most constrained line with unknowns: fewest unknown cells.
// Returns {isRow, index, unknowns}.
function pickLine(width, height, rows, cols, grid) {
  let best = null;
  for (let y = 0; y < height; y++) {
    let u = 0;
    for (let x = 0; x < width; x++) if (grid[y * width + x] === UNKNOWN) u++;
    if (u > 0 && (!best || u < best.unknowns)) best = { isRow: true, index: y, unknowns: u };
  }
  for (let x = 0; x < width; x++) {
    let u = 0;
    for (let y = 0; y < height; y++) if (grid[y * width + x] === UNKNOWN) u++;
    if (u > 0 && (!best || u < best.unknowns)) best = { isRow: false, index: x, unknowns: u };
  }
  return best;
}

// Pick the branch line by fewest consistent placements (capped): among the
// lines with the fewest unknown cells, enumerate placements (cap 128) and
// take the smallest count. Returns {isRow, index, unknowns, placements}
// where placements is null when the count ran over the cap.
function pickBranchLine(width, height, rows, cols, grid) {
  const cands = [];
  for (let y = 0; y < height; y++) {
    let u = 0;
    for (let x = 0; x < width; x++) if (grid[y * width + x] === UNKNOWN) u++;
    if (u > 0) cands.push({ isRow: true, index: y, unknowns: u });
  }
  for (let x = 0; x < width; x++) {
    let u = 0;
    for (let y = 0; y < height; y++) if (grid[y * width + x] === UNKNOWN) u++;
    if (u > 0) cands.push({ isRow: false, index: x, unknowns: u });
  }
  if (cands.length === 0) return null;
  cands.sort((a, b) => a.unknowns - b.unknowns || (a.isRow === b.isRow ? a.index - b.index : (a.isRow ? -1 : 1)));
  let best = null;
  let bestPlacements = null;
  const top = cands.slice(0, 6);
  for (const c of top) {
    const n = c.isRow ? width : height;
    const clue = c.isRow ? rows[c.index] : cols[c.index];
    const known = new Int8Array(n);
    if (c.isRow) {
      for (let x = 0; x < width; x++) known[x] = grid[c.index * width + x];
    } else {
      for (let y = 0; y < height; y++) known[y] = grid[y * width + c.index];
    }
    const pls = enumPlacements(n, clue, known, 128);
    const count = pls ? pls.length : 129;
    if (!best || count < best.count) {
      best = { isRow: c.isRow, index: c.index, unknowns: c.unknowns, count };
      bestPlacements = pls;
    }
  }
  best.placements = bestPlacements;
  return best;
}

// Single-cell probing (lookahead): for unknown cells, try each value with
// propagation; a value that contradicts forces the other value. `full`
// probes every unknown cell (root only); otherwise only the unknown cells
// of the most constrained line. Returns 1 solved, 0 no info,
// -1 contradiction, null when the work budget ran out. Mutates grid.
const PROBE_CELLS_PER_NODE = 10;
const PROBE_MAX_ROUNDS = 100;
function probe(width, height, rows, cols, grid, full) {
  const total = width * height;
  const countUnknown = () => {
    let u = 0;
    for (let i = 0; i < total; i++) if (grid[i] === UNKNOWN) u++;
    return u;
  };
  for (let round = 0; round < PROBE_MAX_ROUNDS; round++) {
    const unkStart = countUnknown();
    let cells = [];
    if (full) {
      for (let y = 0; y < height; y++) {
        for (let x = 0; x < width; x++) {
          if (grid[y * width + x] === UNKNOWN) cells.push({ x, y });
        }
      }
    } else {
      const line = pickLine(width, height, rows, cols, grid);
      if (!line) return 1;
      if (line.isRow) {
        for (let x = 0; x < width && cells.length < PROBE_CELLS_PER_NODE; x++) {
          if (grid[line.index * width + x] === UNKNOWN) cells.push({ x, y: line.index });
        }
      } else {
        for (let y = 0; y < height && cells.length < PROBE_CELLS_PER_NODE; y++) {
          if (grid[y * width + line.index] === UNKNOWN) cells.push({ x: line.index, y });
        }
      }
    }
    if (cells.length === 0) return 1;
    let moved = false;
    for (const cell of cells) {
      const pos = cell.y * width + cell.x;
      if (grid[pos] !== UNKNOWN) continue;
      // Trial A: cell filled. Trial B: cell empty. Both propagated.
      nodesUsed++;
      nodesTotal++;
      if (nodesUsed > nodesCap || nodesTotal > NODES_TOTAL) return null;
      const ga = grid.slice();
      ga[pos] = FILLED;
      const sa = propagate(width, height, rows, cols, ga, [cell.y], [cell.x]);
      nodesUsed++;
      nodesTotal++;
      if (nodesUsed > nodesCap || nodesTotal > NODES_TOTAL) return null;
      const gb = grid.slice();
      gb[pos] = EMPTY;
      const sb = propagate(width, height, rows, cols, gb, [cell.y], [cell.x]);
      if (sa === -1 && sb === -1) return -1;
      if (sa === -1) {
        // Filled contradicts: take the empty trial's propagated grid.
        if (sb === 1) { grid.set(gb); return 1; }
        grid.set(gb);
        moved = true;
        continue;
      }
      if (sb === -1) {
        if (sa === 1) { grid.set(ga); return 1; }
        grid.set(ga);
        moved = true;
        continue;
      }
      if (sa === 1) { grid.set(ga); return 1; }
      if (sb === 1) { grid.set(gb); return 1; }
      // Both stuck: cells both trials agree on are forced in every
      // solution, whichever value this cell takes.
      const seedRows = [];
      const seedCols = [];
      let any = false;
      for (let i = 0; i < total; i++) {
        if (grid[i] === UNKNOWN && ga[i] !== UNKNOWN && ga[i] === gb[i]) {
          grid[i] = ga[i];
          seedRows.push((i / width) | 0);
          seedCols.push(i % width);
          any = true;
        }
      }
      if (any) {
        moved = true;
        const st = propagate(width, height, rows, cols, grid, seedRows, seedCols);
        if (st === -1) return -1;
        if (st === 1) return 1;
      }
    }
    if (!moved) return 0;
    // Stop probing when a round barely moves anything: on loose puzzles
    // probing is wasted work, and the search should have the budget.
    const forced = unkStart - countUnknown();
    if (forced < 50 && forced * 20 < unkStart) return 0;
  }
  return 0;
}
const PROBE_MAX_DEPTH = 2;

// Depth-first search. Returns a solved grid (Int8Array) or null when the
// node budget ran out. Mutates `grid` during the search; on success the
// solved grid is returned, on budget exhaustion the caller's grid is left
// as the best-effort partial state.
function search(width, height, rows, cols, grid, seedRows, seedCols, depth) {
  nodesUsed++;
  nodesTotal++;
  if (nodesUsed > nodesCap || nodesTotal > NODES_TOTAL) return null;
  const status = propagate(width, height, rows, cols, grid, seedRows, seedCols);
  if (status === 1) return grid;
  if (status === -1) return false;
  if (depth === 0) {
    const pr = probe(width, height, rows, cols, grid, true);
    if (pr === 1) return grid;
    if (pr === -1) return false;
    if (pr === null) return null;
  } else if (depth <= PROBE_MAX_DEPTH) {
    const pr = probe(width, height, rows, cols, grid, false);
    if (pr === 1) return grid;
    if (pr === -1) return false;
    if (pr === null) return null;
  }
  const line = pickBranchLine(width, height, rows, cols, grid);
  if (!line) return grid;
  const n = line.isRow ? width : height;
  const clue = line.isRow ? rows[line.index] : cols[line.index];
  const known = new Int8Array(n);
  if (line.isRow) {
    for (let x = 0; x < width; x++) known[x] = grid[line.index * width + x];
  } else {
    for (let y = 0; y < height; y++) known[y] = grid[y * width + line.index];
  }
  const placements = line.placements;
  if (placements && placements.length > 0) {
    // Branch on the line's placements, most-constrained line first. The
    // placement satisfies the branched line, so only the perpendicular
    // lines crossing newly set cells need re-solving.
    for (const pl of placements) {
      const child = grid.slice();
      const changed = [];
      if (line.isRow) {
        for (let x = 0; x < width; x++) {
          if (grid[line.index * width + x] === UNKNOWN) changed.push(x);
          child[line.index * width + x] = pl[x];
        }
        const r = search(width, height, rows, cols, child, [], changed, depth + 1);
        if (r) return r;
      } else {
        for (let y = 0; y < height; y++) {
          if (grid[y * width + line.index] === UNKNOWN) changed.push(y);
          child[y * width + line.index] = pl[y];
        }
        const r = search(width, height, rows, cols, child, changed, [], depth + 1);
        if (r) return r;
      }
      if (nodesUsed > nodesCap || nodesTotal > NODES_TOTAL) return null;
    }
    return false;
  }
  // Too many placements (or none enumerated): branch on a single cell of
  // the most constrained line — filled first, then empty.
  let cell = -1;
  for (let i = 0; i < n; i++) {
    if (known[i] === UNKNOWN) { cell = i; break; }
  }
  for (const v of [FILLED, EMPTY]) {
    const child = grid.slice();
    if (line.isRow) {
      child[line.index * width + cell] = v;
      const r = search(width, height, rows, cols, child, [], [cell], depth + 1);
      if (r) return r;
    } else {
      child[cell * width + line.index] = v;
      const r = search(width, height, rows, cols, child, [cell], [], depth + 1);
      if (r) return r;
    }
    if (nodesUsed > nodesCap || nodesTotal > NODES_TOTAL) return null;
  }
  return false;
}

// Solve one puzzle. Always returns a grid (solved when possible, otherwise
// the best-effort partial grid with unknowns left empty).
function solvePuzzle(puzzle) {
  const { width, height, rows, cols } = puzzle;
  nodesUsed = 0;
  nodesCap = width * height <= 2600 ? NODES_SMALL : NODES_BIG;
  const grid = new Int8Array(width * height);
  const solved = search(width, height, rows, cols, grid, null, null, 0);
  if (solved) return solved;
  // Best effort: the propagated partial grid, unknowns rendered empty.
  const out = new Int8Array(width * height);
  for (let i = 0; i < width * height; i++) out[i] = grid[i] === FILLED ? FILLED : EMPTY;
  return out;
}

// ---------------------------------------------------------------- entrypoint

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Create the output directory first, then clear only its contents.
mkdirSync(O, { recursive: true });
for (const e of readdirSync(O)) rmSync(join(O, e), { recursive: true, force: true });

for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(puzzle);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle.width, puzzle.height, grid));
}
