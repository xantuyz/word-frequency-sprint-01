// Top-10 word frequency, built for CPU time on 0.8-4 MB of lowercase text.
//
// One byte scan feeds two open-addressing tables of our own (a Map of
// strings costs several times more here):
//  - words of at most 10 letters are packed into one base-32 integer
//    (a=1..z=26), left-aligned in 10 digits, so numeric order of the key
//    is lexicographic order of the word and no string is allocated;
//  - longer words are keyed by a 32-bit hash of their bytes and confirmed
//    by comparing the bytes themselves, so hash collisions (crafted or
//    not) can never merge two different words.
// Selection never sorts every distinct word: it finds the 10th-highest
// count, takes the words above it, and fills the remaining places with
// the lexicographically smallest words tied at that count.
const { readdirSync, readFileSync, writeFileSync } = require('node:fs');

const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const name = readdirSync(inDir)[0];
const buf = readFileSync(inDir + '/' + name);
const n = buf.length;

const POW = [1, 32, 1024, 32768, 1048576, 33554432, 1073741824,
  34359738368, 1099511627776, 35184372088832, 1125899906842624];

// Short-word table, sized from the file so the load stays low; it doubles
// if a file ever holds more distinct short words than that allows.
let cap = 1024;
while (cap < n / 8 && cap < 524288) cap *= 2;
let mask = cap - 1;
let keys = new Float64Array(cap);
let counts = new Int32Array(cap);
let slots = new Int32Array(cap);
let used = 0;

// Long-word table: one Int32Array, four fields per slot
// (hash, offset, length, count); a zero hash marks an empty slot.
let lcap = 1024;
while (lcap < n / 64 && lcap < 131072) lcap *= 2;
let lmask = lcap - 1;
let ltab = new Int32Array(lcap * 4);
let lslots = new Int32Array(lcap);
let lused = 0;

function growShort() {
  const oldKeys = keys, oldCounts = counts, oldCap = cap;
  cap *= 2; mask = cap - 1;
  keys = new Float64Array(cap);
  counts = new Int32Array(cap);
  slots = new Int32Array(cap);
  let w = 0;
  for (let s = 0; s < oldCap; s++) {
    const k = oldKeys[s];
    if (k === 0) continue;
    // Rebuild the word's hash from its packed digits.
    let h = 5381;
    for (let pos = 9; pos >= 0; pos--) {
      const d = Math.floor(k / POW[pos]) % 32;
      if (d === 0) break;
      h = Math.imul(h, 33) ^ (96 + d);
    }
    h ^= h >>> 13;
    let idx = h & mask;
    while (keys[idx] !== 0) idx = (idx + 1) & mask;
    keys[idx] = k;
    counts[idx] = oldCounts[s];
    slots[w++] = idx;
  }
}

function growLong() {
  const old = ltab, oldCap = lcap;
  lcap *= 2; lmask = lcap - 1;
  ltab = new Int32Array(lcap * 4);
  lslots = new Int32Array(lcap);
  let w = 0;
  for (let s = 0; s < oldCap; s++) {
    const o = s * 4;
    if (old[o] === 0) continue;
    let idx = (old[o] >>> 0) & lmask;
    while (ltab[idx * 4] !== 0) idx = (idx + 1) & lmask;
    const t = idx * 4;
    ltab[t] = old[o]; ltab[t + 1] = old[o + 1];
    ltab[t + 2] = old[o + 2]; ltab[t + 3] = old[o + 3];
    lslots[w++] = idx;
  }
}

let i = 0;
while (i < n) {
  let c = buf[i];
  if (c < 97) { i++; continue; } // whitespace; letters are 97..122
  const start = i;
  let k = 0, len = 0, h = 5381;
  do {
    if (len < 10) k = k * 32 + (c - 96);
    h = Math.imul(h, 33) ^ c;
    len++; i++;
    if (i >= n) break;
    c = buf[i];
  } while (c >= 97);
  h ^= h >>> 13;
  if (len <= 10) {
    k *= POW[10 - len];
    let idx = h & mask;
    for (;;) {
      const kk = keys[idx];
      if (kk === 0) {
        keys[idx] = k; counts[idx] = 1; slots[used++] = idx;
        if (used > cap * 0.7) growShort();
        break;
      }
      if (kk === k) { counts[idx]++; break; }
      idx = (idx + 1) & mask;
    }
  } else {
    const key = (h | 1) >>> 0;
    let idx = key & lmask;
    for (;;) {
      const o = idx * 4, hh = ltab[o] >>> 0;
      if (hh === 0) {
        ltab[o] = key; ltab[o + 1] = start; ltab[o + 2] = len; ltab[o + 3] = 1;
        lslots[lused++] = idx;
        if (lused > lcap * 0.7) growLong();
        break;
      }
      if (hh === key && ltab[o + 2] === len) {
        const off = ltab[o + 1];
        let eq = true;
        for (let j = 0; j < len; j++) {
          if (buf[off + j] !== buf[start + j]) { eq = false; break; }
        }
        if (eq) { ltab[o + 3]++; break; }
      }
      idx = (idx + 1) & lmask;
    }
  }
}

// A candidate carries p, its first ten letters packed left-aligned, plus
// either s (the whole word, for a long word) or null (a short word, whose
// text unpacks from p). Comparing p first decides almost every tie; a
// short word that prefixes a long one comes first; two long words with
// the same prefix compare as strings.
function lexCmp(a, b) {
  if (a.p !== b.p) return a.p < b.p ? -1 : 1;
  if (a.s === null) return b.s === null ? 0 : -1;
  if (b.s === null) return 1;
  return a.s < b.s ? -1 : 1;
}

function longCandidate(slot, count) {
  const o = slot * 4, off = ltab[o + 1], len = ltab[o + 2];
  let p = 0;
  for (let j = 0; j < 10; j++) p = p * 32 + (buf[off + j] - 96);
  return { p, s: buf.toString('latin1', off, off + len), c: count };
}

function unpack(p) {
  let w = '';
  for (let pos = 9; pos >= 0; pos--) {
    const d = Math.floor(p / POW[pos]) % 32;
    if (d === 0) break;
    w += String.fromCharCode(96 + d);
  }
  return w;
}

const distinct = used + lused;
let picked;
if (distinct <= 10) {
  picked = [];
  for (let u = 0; u < used; u++) {
    const s = slots[u];
    picked.push({ p: keys[s], s: null, c: counts[s] });
  }
  for (let u = 0; u < lused; u++) {
    const s = lslots[u];
    picked.push(longCandidate(s, ltab[s * 4 + 3]));
  }
} else {
  // The 10th-highest count, kept as a tiny ascending list.
  const top = [];
  const feed = (c) => {
    if (top.length < 10) {
      let j = top.length;
      while (j > 0 && top[j - 1] > c) { top[j] = top[j - 1]; j--; }
      top[j] = c;
    } else if (c > top[0]) {
      let j = 0;
      while (j < 9 && top[j + 1] < c) { top[j] = top[j + 1]; j++; }
      top[j] = c;
    }
  };
  for (let u = 0; u < used; u++) feed(counts[slots[u]]);
  for (let u = 0; u < lused; u++) feed(ltab[lslots[u] * 4 + 3]);
  const thresh = top[0];

  picked = [];
  for (let u = 0; u < used; u++) {
    const s = slots[u];
    if (counts[s] > thresh) picked.push({ p: keys[s], s: null, c: counts[s] });
  }
  for (let u = 0; u < lused; u++) {
    const s = lslots[u], c = ltab[s * 4 + 3];
    if (c > thresh) picked.push(longCandidate(s, c));
  }

  // Fill the remaining places with the smallest words tied at thresh,
  // keeping a sorted shortlist no longer than the places left.
  const need = 10 - picked.length;
  const ties = [];
  const offer = (cand) => {
    if (ties.length === need && lexCmp(cand, ties[need - 1]) >= 0) return;
    let j = ties.length < need ? ties.length : need - 1;
    while (j > 0 && lexCmp(cand, ties[j - 1]) < 0) { ties[j] = ties[j - 1]; j--; }
    ties[j] = cand;
  };
  // Most tied words lose to the shortlist's worst on the packed prefix
  // alone; check that before allocating a candidate (or decoding a long
  // word), since one hidden shape ties tens of thousands of words.
  for (let u = 0; u < used; u++) {
    const s = slots[u];
    if (counts[s] !== thresh) continue;
    const p = keys[s];
    if (ties.length === need) {
      const worst = ties[need - 1];
      if (p > worst.p) continue;
      if (p === worst.p && worst.s === null) continue;
    }
    offer({ p, s: null, c: thresh });
  }
  for (let u = 0; u < lused; u++) {
    const s = lslots[u];
    if (ltab[s * 4 + 3] !== thresh) continue;
    if (ties.length === need) {
      const off = ltab[s * 4 + 1];
      let p = 0;
      for (let j = 0; j < 10; j++) p = p * 32 + (buf[off + j] - 96);
      const worst = ties[need - 1];
      if (p > worst.p) continue;
      if (p === worst.p && worst.s === null) continue;
    }
    offer(longCandidate(s, thresh));
  }
  for (const t of ties) picked.push(t);
}

picked.sort((a, b) => (b.c - a.c) || lexCmp(a, b));
let out = '';
for (const t of picked) out += (t.s === null ? unpack(t.p) : t.s) + ' ' + t.c + '\n';
writeFileSync(outDir + '/' + name.slice(0, -3) + '.out', out);
