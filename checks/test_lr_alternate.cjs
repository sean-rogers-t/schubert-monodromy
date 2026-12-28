'use strict';
// Run from the repository root with node checks/test_lr_alternate.cjs (Node 18+).
// Independent integer checks, using no project code. The scan and elimination below
// test the recurrences. Lean compilation, hash tables and geometry are separate checks.
const assert = require('node:assert/strict');
const range = n => Array.from({length: n}, (_, i) => i);
const area = x => x.reduce((s, a) => s + a, 0);
const level = x => x.reduce((s, a, i) => s + (i + 1) * a, 0);
const key = a => a.join(',');
const sum = xs => xs.reduce((s, a) => s + a, 0n);

function shapes(k, m) {
  if (!k) return [[]];
  return range(m + 1).flatMap(a => shapes(k - 1, a).map(v => [a, ...v]));
}

function multisets(vals, total, callback) {
  const recur = (l, i, b) => {
    if (!b) return callback(l);
    for (let j = i; j < vals.length; ++j) {
      const w = area(vals[j]);
      if (w > 0 && w <= b) recur([...l, vals[j]], j, b - w);
    }
  };
  recur([], 0, total);
}

// In two variables, s_(u,v)(x,1) = x^v + ... + x^u. Multiplying by
// the Vandermonde extracts the difference of adjacent middle coefficients.
function twoDegree(l, m) {
  let c = [1n];
  for (const [u, v] of l) {
    const next = Array(c.length + u).fill(0n);
    for (let i = 0; i < c.length; ++i)
      for (let j = v; j <= u; ++j) next[i+j] += c[i];
    c = next;
  }
  return (c[m] ?? 0n) - (c[m-1] ?? 0n);
}

function scan(l) {
  let c = [1n];
  for (const [u, v] of [...l].reverse()) {
    const a = u - v;
    const read = i => c[i] ?? 0n;
    const next = [read(a)];
    const n = c.length + a;
    if (n >= 2) next.push(read(a+1) + (a ? read(a-1) : 0n));
    for (let r = 0; r+2 < n; ++r) {
      const w = next[r] + read(r+2+a) + (r+2 <= a ? read(a-r-2) : 0n)
        - (a <= r ? read(r-a) : 0n);
      assert(w >= 0n, 'window underflow');
      next.push(w);
    }
    c = next;
  }
  return c[0];
}

function checkTwo() {
  let cases = 0, zero = 0, one = 0, many = 0;
  for (let m = 0; m <= 10; ++m) {
    multisets(shapes(2,m), 2*m, l => {
      const d = twoDegree(l,m);
      for (const t of [l, [...l].reverse(), [[0,0],...l,[0,0]]])
        assert.equal(scan(t), d);
      ++cases;
      if (!d) ++zero;
      else if (d === 1n) ++one;
      else ++many;
    });
  }
  assert.equal(cases, 38021);
  console.log('two rows, widths 0..10', {cases, zero, one, many});
  let jumps = 0, emptyShort = 0;
  for (let m = 2; m <= 12; ++m) {
    const flat = range(m).map(i => [i+1,0]);
    for (let a = 0; a < m; ++a) for (let b = 0; a+b+2 <= m; ++b) {
      multisets(flat, 2*m-a-b-2, l => {
        const d = twoDegree([[a+1,0],[b+1,0],...l], m);
        const f = twoDegree([[a+b+2,0],...l], m);
        const s = twoDegree([[a+1,1],[b,0],...l], m);
        assert(f > 0n && s >= 0n);
        assert.equal(d, f+s);
        if (!s) ++emptyShort;
        ++jumps;
      });
    }
  }
  assert.equal(jumps, 33597);
  assert.equal(emptyShort, 1185);
  console.log('valid jumps, widths 2..12', {jumps, emptyShort});
}

// First independent reference. The branching rule over interlacing lower-rank
// shapes gives s_y in k variables. Extract x^(z+delta) from A_(x+delta) s_y,
// with delta = (k-1,...,0) and A the alternating determinant.
function signs(s) {
  if (!s.length) return [[1n, []]];
  return s.flatMap((x,i) => signs(s.filter(y => x !== y))
    .map(([d,r]) => [i%2 ? -d : d, [x,...r]]));
}
const cache = new Map();
function schur(y) {
  if (!y.length) return [[[],1n]];
  if (cache.has(key(y))) return cache.get(key(y));
  const ans = new Map(), un = area(y);
  function branch(i,p) {
    if (i+1 < y.length) {
      for (let j = y[i+1]; j <= y[i]; ++j) branch(i+1,[...p,j]);
      return;
    }
    const rem = un - area(p);
    for (const [q,c] of schur(p)) {
      const t = [...q,rem], u = key(t);
      if (!ans.has(u)) ans.set(u,[t,0n]);
      ans.get(u)[1] += c;
    }
  }
  branch(0,[]);
  const t = Array.from(ans.values());
  cache.set(key(y),t);
  return t;
}

// Second independent reference. Enumerate the literal skew tableaux of shape
// z/x and content y in ballot order. Entries use zero-based letters.
function tableaux(x,y,z) {
  if (x.some((v,i) => v > z[i])) return 0n;
  const cells = z.flatMap((v,i) => range(v-x[i]).map(j => [i,v-1-j]));
  const table = z.map(v => Array(v).fill(-1));
  const counts = y.map(() => 0);
  function fill(t) {
    if (t === cells.length) return 1n;
    const [i,j] = cells[t];
    const above = table[i-1]?.[j] ?? -1;
    const right = table[i][j+1] ?? (y.length-1);
    let total = 0n;
    for (let a = above+1; a <= right; ++a) {
      if (counts[a] >= y[a] || (a && counts[a] >= counts[a-1])) continue;
      ++counts[a];
      table[i][j] = a;
      total += fill(t+1);
      --counts[a];
    }
    table[i][j] = -1;
    return total;
  }
  return fill(0);
}

// Triangular elimination: add the last deleted row by a horizontal strip,
// then remove other horizontal extensions using strictly lower-level rows.
function checkBox(k,m) {
  const P = shapes(k,m), N = P.length, indices = range(N);
  const dict = new Map(P.map((x,i) => [key(x),i]));
  const id = x => dict.get(key(x));
  const dual = P.map(x => id([...x].reverse().map(o => m-o)));
  const w = P.map(area), lev = P.map(level);
  const layer = range(k*m+1).map(a => indices.filter(i => w[i] === a));
  const across = (x,z) => x.every((a,i) => a <= z[i] && (!i || z[i] <= x[i-1]));
  const strip = P.map(x => P.map(z => across(x,z)));
  const last = P.map(x => x.findLastIndex(t => t > 0));
  const cut = P.map((x,i) => last[i] > 0 ? id(x.map((a,j) => j < last[i] ? a : 0)) : undefined);
  const alt = P.map((x,i) => last[i] > 0 ? layer[w[i]].filter(j => j !== i && strip[cut[i]][j]) : []);
  const order = [...indices].sort((a,b) => lev[a]-lev[b]);
  for (const y of order) {
    if (last[y] <= 0) continue;
    assert(strip[cut[y]][y] && lev[cut[y]] < lev[y]);
    for (const u of alt[y]) assert(lev[u] < lev[y]);
  }
  const permutations = signs(range(k));
  const sm = P.map(y => new Map(schur(y).map(([x,c]) => [key(x),c])));
  const calc = (x,y,z) => permutations.reduce((t,[d,p]) =>
    t + d * (sm[y].get(key(p.map((j,i) => P[z][i]-i-P[x][j]+j))) ?? 0n), 0n);
  function mul(v,b) {
    const T = P.map(() => Array(N).fill(0n));
    for (const y of order) {
      const p = cut[y], row = last[y] <= 0;
      const V = row ? v : T[p];
      const src = layer[b+(row ? 0 : w[p])] ?? [];
      for (const z of layer[b+w[y]] ?? []) {
        const L = src.reduce((x,i) => x + (strip[i][z] ? V[i] : 0n), 0n);
        const R = sum(alt[y].map(j => T[j][z]));
        assert(L >= R, 'triangular underflow');
        T[y][z] = L-R;
      }
    }
    return T;
  }
  let checked = 0, nonzero = 0, max = 0n, pieri = 0;
  const pairs = indices.map(i => {
    const T = mul(indices.map(j => i === j ? 1n : 0n), w[i]);
    return indices.map(j => {
      const entries = [];
      for (const z of layer[w[i]+w[j]] ?? []) {
        const r = calc(i,j,z);
        assert.equal(T[j][z],r);
        assert.equal(tableaux(P[i],P[j],P[z]),r);
        ++checked;
        if (!P[j][1]) ++pieri;
        if (r > 0n) {
          entries.push([z,r]);
          ++nonzero;
        }
        if (r > max) max = r;
      }
      return entries;
    });
  });
  console.log(k+'x'+m, {checked, nonzero, pieri, max});
  // Compare support shortcuts on every ordered input pair. In particular,
  // an immediate empty list is a stronger statement than failure at top grade.
  for (const i of indices) for (const j of indices) {
    const full = w[i]+w[j], expected = pairs[i][j].map(([z]) => z);
    let support;
    if (!w[i]) support = [j];
    else if (!w[j]) support = [i];
    else if (full > k*m) support = [];
    else if (full === k*m) support = dual[i]===j ? [N-1] : [];
    else if (P[i].some((a,r) => a+P[j][k-1-r]>m)) support = [];
    else {
      const [x,y] = lev[j]-w[j] <= lev[i]-w[i] ? [i,j] : [j,i];
      support = last[y]<=0 ? layer[full].filter(z => strip[x][z]) : pairs[x][y].map(([z]) => z);
    }
    assert.deepEqual(support,expected);
  }
  function product(l) {
    let v = new Map([[0,1n]]);
    for (const j of l) {
      const next = new Map();
      for (const [i,x] of v)
        for (const [z,c] of pairs[i][j])
          next.set(z,(next.get(z) ?? 0n)+x*c);
      v = next;
    }
    return v;
  }
  function split(l) {
    const s = Math.floor(l.length/2), u = product(l.slice(0,s)), v = product(l.slice(s));
    return sum([...u].map(([i,c]) => c * (v.get(dual[i]) ?? 0n)));
  }
  if (k === 4 && (m === 4 || m === 5)) {
    let zero = 0, one = 0, many = 0;
    multisets(P,k*m,l => {
      const idx = l.map(id);
      const d = product(idx).get(N-1) ?? 0n;
      assert.equal(split(idx),d);
      if (!d) ++zero;
      else if (d === 1n) ++one;
      else ++many;
    });
    assert.deepEqual([zero,one,many],m===4 ? [3101,2413,7286] : [26089,13942,81533]);
    console.log('top multisets, '+k+'x'+m, {zero, one, many, total:zero+one+many});
  }
  if (k === 4 && m === 5) {
    const h = id([3,2,1,0]), z = id([5,4,2,1]);
    assert.equal(product([h,h]).get(z),4n);
    assert.equal(split([id([4,3,1,0]),h,h]),4n);
  }
  if (k === 4 && m === 4) {
    const h = id([2,2,0,0]);
    assert.equal(product([h,h]).size,6);
    assert.equal(split([h,h,h,h]),6n);
  }
  return checked;
}

checkTwo();
const boxes = [[0,0],[0,3],[3,0],[2,8],[3,5],[4,4],[4,5],[5,4]];
const checked = boxes.reduce((s,[k,m]) => s+checkBox(k,m),0);
assert.equal(checked,103376);

// Arithmetic certificates. Enumerate every normalized sequence of total
// degree at most 256 and rank at most 8, then compare the small-option search.
function checkCertificates() {
  function choose(n,j) {
    let u = 1;
    for (let i=1; i<=j; ++i) u = u*(n+1-i)/i;
    assert(Number.isSafeInteger(u));
    return u;
  }
  const D = 256, R = 8;
  const letters = [];
  for (let j=1; j<=R; ++j) {
    for (let n=2*j; n<=D; ++n) {
      const c = choose(n,j);
      if (c>D) break;
      letters.push([n,j,c]);
    }
  }
  const all = new Map();
  function visit(l,d,r) {
    const k = key([d,r]);
    if (!all.has(k)) all.set(k,[]);
    all.get(k).push(l);
    for (const [n,j,c] of letters)
      if (d*c<=D && r+j<=R) visit([...l,[n,j]],d*c,r+j);
  }
  visit([],1,0);
  const many = 'many';
  function search(d,r) {
    if (!r) return d === 1 ? [] : null;
    if (r === 1) return d >= 2 ? [[d,1]] : null;
    if (d <= 1) return null;
    let p = 2;
    while (d % p) ++p;
    let e = 1;
    while (p ** (e+1) <= d) ++e;
    if (p ** e === d) return e===r ? Array(r).fill([p,1]) : r<e ? many : null;
    const options = [];
    for (let a=1; a*a<=d; ++a) if (!(d%a)) options.push([a,1],[d/a,1]);
    for (let j=2; j<=r; ++j)
      for (let n=2*j; n<=Math.floor(Math.sqrt(2*d))+1; ++n) options.push([n,j]);
    let out = null;
    for (const [n,j] of options) {
      const c = choose(n,j);
      if (2*j>n || d%c) continue;
      const t = search(d/c,r-j);
      if (t === null) continue;
      if (t === many) return many;
      const v = [[n,j],...t];
      if (out && key(out) !== key(v)) return many;
      out = v;
    }
    return out;
  }
  for (let d=1; d<=D; ++d) for (let r=0; r<=R; ++r) {
    const a = all.get(key([d,r])) ?? [];
    assert.deepEqual(search(d,r),a.length > 1 ? many : (a[0] ?? null));
  }
  assert.equal(all.get('6,2').length,3);
  assert.deepEqual(search(35,3),[[7,3]]);
  console.log('arithmetic fits', JSON.stringify({cases:D*(R+1), ambiguous:all.get('6,2'), unique:search(35,3)}));
}
checkCertificates();

console.log('OK', {checked});
