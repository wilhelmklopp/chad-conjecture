import Shepp.Block

/-!
# Objects used in the proof of the upper bound

A polynomial's coefficients act as kicks at times `0, 1, 2, …` on a particle at rest; `pos v k` is its
position at time `k`. In the comparison model each kick has an independent uniform time.
`cube m` is the law of `m` independent uniform variables on `[-1, 1]`.
-/

open MeasureTheory Finset

namespace Shepp

variable {m N : ℕ}

/-- `m` independent uniform variables on `[-1, 1]`. -/
noncomputable abbrev cube (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => unif

/-- The linear form `∑ b j * u j`. -/
def lin (b u : Fin m → ℝ) : ℝ := ∑ j, b j * u j

/-- The sign `1` or `-1`. -/
def sg (e : Bool) : ℝ := if e then 1 else -1

/-- Mean over `m` independent fair signs. -/
noncomputable def avgSign (F : (Fin m → ℝ) → ℝ) : ℝ :=
  (∑ e : Fin m → Bool, F fun j => sg (e j)) / 2 ^ m

/-- Mean over a uniformly random permutation. -/
noncomputable def avgPerm (F : Equiv.Perm (Fin m) → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin m), F σ) / m.factorial

/-- All entries of `b` but the `i`-th. -/
def others (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : Fin m → ℝ := fun j => b (i.succAbove j)

/-- Positive magnitudes without a rational linear relation. -/
def Generic (b : Fin N → ℝ) : Prop :=
  (∀ j, 0 < b j) ∧ ∀ c : Fin N → ℤ, c ≠ 0 → ∑ j, (c j : ℝ) * b j ≠ 0

/-- Position at time `k` if the kick `v j` comes at time `j`. -/
def pos (v : Fin N → ℝ) (k : ℕ) : ℝ := ∑ j : Fin N, v j * ((k - (j : ℕ) : ℕ) : ℝ)

open Classical in
/-- The number of passages of the particle from one side of `0` to the other: between integer times
up to `N`, and after time `N`, when its velocity is `∑ v j`. -/
noncomputable def passages (v : Fin N → ℝ) : ℕ :=
  #{k ∈ range N | pos v k * pos v (k + 1) < 0} + if pos v N * ∑ j, v j < 0 then 1 else 0

/-- Mean number of passages for the magnitudes `b` in random order with random signs. -/
noncomputable def meanPass (b : Fin N → ℝ) : ℝ :=
  avgPerm fun π => avgSign fun e => (passages fun j => e j * b (π j) : ℝ)

/-- The centred weights of a random permutation, scaled into `(-1, 1)`: the discrete counterpart of
independent uniform variables on `[-1, 1]`. -/
noncomputable def wt (σ : Equiv.Perm (Fin m)) : Fin m → ℝ :=
  fun j => (2 * ((σ j : ℕ) : ℝ) + 1 - m) / (m + 1)

open Classical in
/-- Probability that `|∑ wt σ j * v j| < |∑ v j|` for a random permutation. -/
noncomputable def PD (v : Fin m → ℝ) : ℝ :=
  avgPerm fun σ => if |lin v (wt σ)| < |∑ j, v j| then 1 else 0

/-- Probability that `|∑ u j * v j| < |∑ v j|` for independent uniform `u j` on `[-1, 1]`. -/
noncomputable def PC (v : Fin m → ℝ) : ℝ := (cube m).real {u | |lin v u| < |∑ j, v j|}

open Classical in
/-- The increment of `k * meanPass` in the integer-time model, twice. -/
noncomputable def Fd (b : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i, avgSign fun e => if |lin (others b i) e| < b i then PD (fun j => others b i j * e j) else 0

open Classical in
/-- The same for independent uniform times. -/
noncomputable def Fc (b : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i, avgSign fun e => if |lin (others b i) e| < b i then PC (fun j => others b i j * e j) else 0

/-- The density of `∑ b j * u j`, `u` uniform on the cube, written with the first coordinate. -/
noncomputable def dens (b : Fin (m + 1) → ℝ) (x : ℝ) : ℝ :=
  (cube m).real {u | |x - lin (others b 0) u| ≤ b 0} / (2 * b 0)

/-- Probability of a passage after time one in the model with uniform times. -/
noncomputable def exceed (b : Fin N → ℝ) : ℝ :=
  avgSign fun e => (cube N).real {u | |lin b e| < lin b u}

/-- The mean of `φ` on the slice `∑ b j * u j = 0` of the cube, weighted by the density there, written
by solving for the `i`-th coordinate. -/
noncomputable def slice (b : Fin (m + 1) → ℝ) (φ : (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)) : ℝ :=
  (∫ u in {u : Fin m → ℝ | |lin (others b i) u| ≤ b i},
    φ (i.insertNth (-(lin (others b i) u) / b i) u) ∂(cube m)) / (2 * b i)

end Shepp
