import Shepp.Ceiling.SharpEnd

/-!
# Computing the rows

A row is computed from `m₀`, `m₁`, the cut `r` and the parameter `η`, with exact rational numbers and explicit
rounding. Nothing is proved about these functions: every computed row is checked against `Row.ok`.
-/

namespace Shepp.Build

/-- Digit by digit: the largest `c < 2 ^ b` with `(acc + c) ^ k ≤ N`, added to `acc`. -/
def rtAux (k N : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc => if (acc + 2 ^ b) ^ k ≤ N then rtAux k N b (acc + 2 ^ b) else rtAux k N b acc

/-- The integer part of the `k`-th root. -/
def rt (k N : ℕ) : ℕ := rtAux k N 45 0

/-- Rounding up to a multiple of `1 / k`. -/
def up (k : ℕ) (x : ℚ) : ℚ := ((x.num * k / x.den + 1 : ℤ) : ℚ) / k

/-- An upper bound for the square root. -/
def sqrtUp (k : ℕ) (x : ℚ) : ℚ := ((rt 2 (x.num.toNat * k ^ 2 / x.den) + 1 : ℕ) : ℚ) / k

/-- A lower bound for the square root. -/
def sqrtDn (k : ℕ) (x : ℚ) : ℚ := ((rt 2 (x.num.toNat * k ^ 2 / x.den) : ℕ) : ℚ) / k

/-- An upper bound for the cube root. -/
def cbrtUp (k : ℕ) (x : ℚ) : ℚ := ((rt 3 (x.num.toNat * k ^ 3 / x.den) + 1 : ℕ) : ℚ) / k

/-- The row for `m₀ ≤ m ≤ m₁` with the cut `r`. -/
def mkRow (m0 m1 : ℕ) (weighted : Bool) (r η : ℚ) : Row :=
  let t := cbrtUp 10000000 (1 / m0)
  let s0 := sqrtDn 1000 m0
  let s1 := sqrtUp 1000 m1
  let j := sqrtUp 10000000 (3 / (m0 + 1))
  let K := max (527 / 100) (up 100000 (12516 / 10000 * (1 / r + 2 * r)))
  let c : ℚ := 1 + 1 / m0
  let d := sqrtDn 100000 (1 - c * r ^ 2)
  let s := sqrtDn 100000 (1 - 2 * r ^ 2)
  let A := up 100000 (c * r / d)
  let w := if weighted then sqrtUp 1000 (1 + 16 / 5 * A ^ 2) else 0
  let e0 := if weighted then up 1000000000000 (1 / (1 + 2 / (9 * A ^ 2) / 128) ^ 128) else 0
  let T := if weighted then up 1000000 (4607 / 10000 * (6 / 5 * (1 + 2 / m0) * A ^ 2 + 23 / 5 * (A / s0)
      + 3 / 2 * (A / m0)) + 36 * A / m0 + 2 * (2152 / 1000 * A ^ 2 * w + 288 * A ^ 3 / m0)) else 0
  let G := up 1000000 (2 * (1 + r ^ 2 / (m0 * d ^ 2)) * ((69099 / 100000 + 14 / 100 * (r / s) ^ 2) / s)
      + j / d ^ 2)
  let Z := max 0 (up 1000000 ((c * G + T / d) / (1 - η) - 2 * (69098 / 100000 - 14 / 100 * r ^ 2)))
  let L := t * K + 1 / (m0 * r) + 81 / 100 * (2 / r + 1) / s0
  let S := if weighted
    then Z + ((c * G + T) * (4 * A) / s0 + (5 / (4 * η * s0) + s1 * e0)) / (1 - η) * (81 / 100)
    else Z + (c * G * (2 * A) / s0 + (11 / 50 * A ^ 2 * s1 + 29 / 5 / s0) / (4 * η)) / (1 - η) * (81 / 100)
  { m0, m1, weighted, t, s0, s1, j, r, K, d, s, A, η, w, e0, T, G, Z, E := up 100000 (max L S) }

/-- `k` rows with the ratio `p / q` and the same parameters. -/
def run (last p q : ℕ) (weighted : Bool) (r η : ℚ) : ℕ → ℕ → List Row × ℕ
  | 0, a => ([], a)
  | k + 1, a =>
    let c := min last (max (a + 1) (a * p / q))
    let l := run last p q weighted r η k c
    (mkRow a c weighted r η :: l.1, l.2)

/-- The rows from a list of `(k, p, q, weighted, r, η)`. -/
def rows (last : ℕ) : ℕ → List (ℕ × ℕ × ℕ × Bool × ℚ × ℚ) → List Row
  | _, [] => []
  | a, (k, p, q, wt, r, η) :: l =>
    let x := run last p q wt r η k a
    x.1 ++ rows last x.2 l

/-- The row for `m + 1` magnitudes. -/
def mkLevel (m : ℕ) : ℚ × ℚ × ℚ :=
  let w := walkQ (m + 1)
  let β := cbrtUp 100000 ((77 / 50) ^ 2 / (m + 1))
  let u := sqrtUp 100000 ((77 / 50) ^ 2 + (1 + 1 / m) * (1 - β) ^ 2)
  (β, u, up 100000 (min w (u + β * w) - 1))

/-- The rows for `m = a, …, a + k - 1`. -/
def levels (a k : ℕ) : List (ℚ × ℚ × ℚ) := (List.range k).map fun i => mkLevel (a + i)

end Shepp.Build
