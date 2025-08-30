#!/usr/bin/env node
// Shamir-style secret recovery with faulty-share tolerance (no Python).
// Usage:
//   node solve.js < input.json
// or:
//   node solve.js path/to/input.json

const fs = require("fs");

// -------------------- Utilities: BigInt Fraction --------------------
class Frac {
  constructor(num, den = 1n) {
    if (den === 0n) throw new Error("Zero denominator");
    if (den < 0n) { num = -num; den = -den; }
    const g = Frac.gcd(Frac.abs(num), den);
    this.n = num / g;
    this.d = den / g;
  }
  static abs(x) { return x < 0n ? -x : x; }
  static gcd(a, b) { while (b) { const t = a % b; a = b; b = t; } return a; }
  static fromInt(x) { return new Frac(BigInt(x), 1n); }

  add(other) { return new Frac(this.n * other.d + other.n * this.d, this.d * other.d); }
  sub(other) { return new Frac(this.n * other.d - other.n * this.d, this.d * other.d); }
  mul(other) { return new Frac(this.n * other.n, this.d * other.d); }
  div(other) {
    if (other.n === 0n) throw new Error("Division by zero");
    return new Frac(this.n * other.d, this.d * other.n);
  }
  eq(other) { return this.n === other.n && this.d === other.d; }
  isInteger() { return this.d === 1n; }
  toBigInt() {
    if (!this.isInteger()) throw new Error("Not an integer fraction");
    return this.n;
  }
}

// -------------------- Base conversion to BigInt --------------------
function charToDigit(c) {
  const code = c.charCodeAt(0);
  if (code >= 48 && code <= 57) return BigInt(code - 48);            // 0-9
  if (code >= 97 && code <= 122) return BigInt(code - 97 + 10);       // a-z
  if (code >= 65 && code <= 90) return BigInt(code - 65 + 10);        // A-Z (just in case)
  throw new Error(`Invalid digit: ${c}`);
}

function parseInBase(str, base) {
  const B = BigInt(base);
  let val = 0n;
  for (const ch of str.trim()) {
    const d = charToDigit(ch);
    if (d >= B) throw new Error(`Digit ${ch} out of range for base ${base}`);
    val = val * B + d;
  }
  return val;
}

// -------------------- Lagrange interpolation over Q (Fractions) --------------------
function lagrangeAtX(x0, subset) {
  // subset: array of {x: BigInt, y: BigInt}
  let sum = new Frac(0n, 1n);
  for (let j = 0; j < subset.length; j++) {
    const xj = subset[j].x;
    const yj = subset[j].y;
    let num = new Frac(1n, 1n);
    let den = new Frac(1n, 1n);
    for (let m = 0; m < subset.length; m++) {
      if (m === j) continue;
      const xm = subset[m].x;
      num = num.mul(new Frac(x0 - xm, 1n));
      den = den.mul(new Frac(xj - xm, 1n));
    }
    const basis = num.div(den);
    sum = sum.add(new Frac(yj, 1n).mul(basis));
  }
  return sum;
}

function lagrangeAtZero(subset) {
  return lagrangeAtX(0n, subset);
}

// -------------------- Combinatorics --------------------
function* kCombinations(arr, k) {
  const n = arr.length;
  const idx = Array.from({ length: k }, (_, i) => i);
  const getCombo = () => idx.map(i => arr[i]);

  if (k === 0) { yield []; return; }
  if (k > n) return;

  yield getCombo();
  while (true) {
    let i = k - 1;
    while (i >= 0 && idx[i] === i + n - k) i--;
    if (i < 0) break;
    idx[i]++;
    for (let j = i + 1; j < k; j++) idx[j] = idx[j - 1] + 1;
    yield getCombo();
  }
}

// -------------------- Main solve --------------------
function solve(jsonObj) {
  const { keys, ...rest } = jsonObj;
  const n = Number(keys.n);
  const k = Number(keys.k);
  if (!Number.isInteger(n) || !Number.isInteger(k) || k < 2 || k > n) {
    throw new Error("Invalid n/k");
  }

  // Parse points
  const points = [];
  for (const key of Object.keys(rest)) {
    const x = BigInt(key);
    const base = Number(rest[key].base);
    const v = String(rest[key].value);
    const y = parseInBase(v, base);
    points.push({ x, y });
  }
  if (points.length !== n) {
    // Not fatal, but warn
    // console.warn("Warning: keys.n does not match actual count; proceeding.");
  }

  // Find best subset (max inliers)
  let best = null; // {inliersCount, subset, secretFrac}
  for (const subset of kCombinations(points, k)) {
    // Compute secret = f(0)
    let s0;
    try { s0 = lagrangeAtZero(subset); } catch { continue; }

    // Count inliers among all n points
    let count = 0;
    for (const p of points) {
      const yp = lagrangeAtX(p.x, subset);
      if (yp.eq(new Frac(p.y, 1n))) count++;
    }

    if (!best || count > best.inliersCount) {
      best = { inliersCount: count, subset, secretFrac: s0 };
    }
  }

  if (!best || best.inliersCount < k) {
    throw new Error("Could not find a consistent polynomial of degree k-1");
  }

  // Determine faulty points (those not fitted by best subset)
  const faulty = [];
  for (const p of points) {
    const yp = lagrangeAtX(p.x, best.subset);
    if (!yp.eq(new Frac(p.y, 1n))) faulty.push(p.x.toString());
  }

  // Secret must be integer for these tasks
  if (!best.secretFrac.isInteger()) {
    throw new Error(`Recovered secret is not an integer: ${best.secretFrac.n}/${best.secretFrac.d}`);
  }

  return {
    secret: best.secretFrac.toBigInt().toString(),
    inliers: best.inliersCount,
    faulty
  };
}

// -------------------- I/O --------------------
function readJSONFromArgOrStdin() {
  if (process.argv[2]) {
    return JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  }
  const data = fs.readFileSync(0, "utf8");
  return JSON.parse(data);
}

try {
  const obj = readJSONFromArgOrStdin();
  const result = solve(obj);
  console.log(JSON.stringify(result, null, 2));
} catch (e) {
  console.error("Error:", e.message);
  process.exit(1);
}
