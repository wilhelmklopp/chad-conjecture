import Shepp.Ceiling.Continuous
import Shepp.Ceiling.Key

/-!
# Random exponents: definitions

The random function is `∑ ε j * b j * x ^ t j` with fair signs `ε j` and exponents `t j` uniform on
`[0, 1]`, all independent. We describe signs and exponents together by one point `w` of the cube
`[-1, 1] ^ N`: `ε j` is the sign of `w j` and `t j = 1 - |w j|`. A particle at rest at `0` gets at time
`t j` a kick that changes its velocity by `ε j * b j`; `path b w r` is its position at time `r`. At
time `1` it is at `lin b w`, and from then on it has the velocity `sig b w`.
-/

open MeasureTheory Finset

namespace Shepp

open ContinuousModel (sn sig)

variable {m N : ℕ}

/-- Position at time `r` if the kick `sn (w j) * b j` comes at time `1 - |w j|`. -/
noncomputable def path (b w : Fin N → ℝ) (r : ℝ) : ℝ :=
  ∑ j, b j * sn (w j) * max (r - (1 - |w j|)) 0

/-- `X` takes values of alternating strict signs at some `s + 1` successive points of `A`. -/
def Alternates (X : ℝ → ℝ) (A : Set ℝ) (s : ℕ) : Prop :=
  ∃ r : Fin (s + 1) → ℝ, StrictMono r ∧ (∀ i, r i ∈ A) ∧ ∀ i : Fin s, X (r i.castSucc) * X (r i.succ) < 0

/-- The number of changes of side of `X` on `A`. -/
noncomputable def crossings (X : ℝ → ℝ) (A : Set ℝ) : ℕ := sSup {s | Alternates X A s}

/-- Mean number of passages through `0` for the magnitudes `b` with random signs at random times. -/
noncomputable def meanCross (b : Fin N → ℝ) : ℝ :=
  ∫ w, (crossings (path b w) (Set.Ioi 0) : ℝ) ∂cube N

/-- The random function `∑ ε j * b j * x ^ t j`. -/
noncomputable def expSum (b w : Fin N → ℝ) (x : ℝ) : ℝ := ∑ j, b j * sn (w j) * x ^ (1 - |w j|)

/-- `H_n - 1 = 1/2 + … + 1/n` for `n = k + 1`. -/
noncomputable def harm (k : ℕ) : ℝ := ∑ s ∈ range k, 1 / ((s : ℝ) + 2)

/-- For the largest magnitude `b 0` with its sign `e 0`: the mean of `(1 - e 0 * sgn Σ) * P(|Z| < |Σ|)`. -/
noncomputable def Lam (b : Fin (m + 1) → ℝ) : ℝ :=
  avgSign fun e => (1 - e 0 * sn (lin b e)) * (cube (m + 1)).real {u | |lin b u| < |lin b e|}

/-- All magnitudes but the largest two. -/
def small (b : Fin (m + 2) → ℝ) : Fin m → ℝ := others (others b 0) 0

/-- `E min (|Z_D| / b, 1)`, `b` the second largest magnitude, `D` the others. -/
noncomputable def qq (b : Fin (m + 2) → ℝ) : ℝ := ∫ u, min (|lin (small b) u| / b 1) 1 ∂cube m

/-- `8 E (Σ_C - a)⁺ f_B (Σ_C - a)`, `a` the largest magnitude, `C` the others. -/
noncomputable def JJ (b : Fin (m + 2) → ℝ) : ℝ :=
  8 * avgSign fun e => max (lin (others b 0) e - b 0) 0 * dens b (lin (others b 0) e - b 0)

/-! ### The reduction to one real variable

For `b 0 ≥ b 1 ≥ …` write `a = b 0`, `b = b 1`, `D` for the other magnitudes, `u = a - b`, `v = a + b`,
`M` for the density of `Z_B` at `0` and `x = |Σ_D|`. -/

/-- `P (|∑ c j * u j| < t)`. -/
noncomputable def GG (c : Fin N → ℝ) (t : ℝ) : ℝ := (cube N).real {u | |lin c u| < t}

/-- Upper bound for the contribution of `|Σ_D| = x` to `Fc b`. -/
noncomputable def RR (b : Fin (m + 2) → ℝ) (x : ℝ) : ℝ :=
  if x ≤ b 0 - b 1 then (GG (others b 0) (b 1 + x) + GG (others b 0) |b 1 - x|) / 2
  else if x ≤ b 0 + b 1 then
    (GG (others b 0) |b 1 - x| + GG (others b 1) |b 0 - x|) / 2 + dens b 0 * x
  else 2 * dens b 0 * x

/-- The contribution of `|Σ_D| = x` to `JJ b`. -/
noncomputable def jj (b : Fin (m + 2) → ℝ) (x : ℝ) : ℝ :=
  2 * (max (x - (b 0 - b 1)) 0 * dens b (x - (b 0 - b 1)) +
    max (x - (b 0 + b 1)) 0 * dens b (x - (b 0 + b 1)))

end Shepp
