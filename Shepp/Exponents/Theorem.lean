import Shepp.Exponents.Sharp
import Shepp.Exponents.Simple

/-!
# Random exponents: the theorem, zeros counted with multiplicity

`expectedRootsMult a` is the mean number of zeros of `∑ ε j * a j * x ^ t j` in `(0, ∞)`, counted with
multiplicity, for independent fair signs `ε j` and independent `t j`, uniform on `[0, 1]`.
-/

open Finset

namespace Shepp

/-- **The upper bound.** For `N = m + 1` terms and arbitrary positive magnitudes `a` the mean number of
positive zeros, counted with multiplicity, is at most `1/2 + 1/3 + … + 1/N`. -/
theorem expectedRootsMult_le_harmonic {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : ∀ j, 0 < a j) :
    expectedRootsMult a ≤ ENNReal.ofReal (∑ s ∈ range m, 1 / ((s : ℝ) + 2)) :=
  (expectedRootsMult_eq ha).trans_le (expectedRoots_le_harmonic a ha)

/-- **No smaller bound holds.** For every `c < 1/2 + … + 1/N` there are magnitudes with a larger mean. -/
theorem exists_lt_expectedRootsMult {m : ℕ} {c : ENNReal}
    (hc : c < ENNReal.ofReal (∑ s ∈ range m, 1 / ((s : ℝ) + 2))) :
    ∃ a : Fin (m + 1) → ℝ, (∀ j, 0 < a j) ∧ c < expectedRootsMult a := by
  rw [← iSup_expectedRoots m] at hc
  obtain ⟨a, ha⟩ := lt_iSup_iff.1 hc
  obtain ⟨h, ha⟩ := lt_iSup_iff.1 ha
  exact ⟨a, h, by rwa [expectedRootsMult_eq h]⟩

end Shepp
