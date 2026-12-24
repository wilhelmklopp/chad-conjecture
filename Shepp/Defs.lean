module

public import Mathlib

/-!
# Definitions used in Theorem S and its corollaries

Together with Mathlib these are all the definitions in the statements of `Shepp/Main.lean`.
-/

@[expose] public section

open MeasureTheory

namespace Shepp

/-- The set of real zeros of the polynomial `a 0 + a 1 * x + … + a n * x ^ n`. -/
def realZeros {n : ℕ} (a : Fin (n + 1) → ℝ) : Set ℝ :=
  {x : ℝ | ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0}

/-- The expected number of distinct real zeros of `a 0 + a 1 * x + … + a n * x ^ n`, where the
coefficients `a 0, …, a n` are independent, each with law `μ`. -/
noncomputable def expectedZeros (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ a : Fin (n + 1) → ℝ, ((realZeros a).ncard : ℝ) ∂(Measure.pi fun _ => μ)

end Shepp
