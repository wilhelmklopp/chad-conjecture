import Shepp.TheoremE.Main
import Shepp.Gauss.Multiplicity

/-! # Theorem E with the zeros counted with multiplicity, as in the supplement -/

open MeasureTheory Filter

namespace Shepp.Lower

/-- **Theorem E**, zeros counted with multiplicity (Mathlib's `Polynomial.roots`). -/
theorem liminf_law_roots_eq_zero :
    liminf (fun n : ℕ => (((∫ a : Fin (n + 1) → ℝ, ((∑ l : Fin (n + 1),
        Polynomial.C (a l) * Polynomial.X ^ (l : ℕ)).roots.card : ℝ) ∂(Measure.pi fun _ => law))
      / Real.log n : ℝ) : EReal)) atTop = 0 := by
  have hatom : ∀ x, law {x} = 0 := fun x => law_absolutelyContinuous (by simp)
  simp_rw [integral_card_roots_eq law hatom]
  exact liminf_law_eq_zero

end Shepp.Lower
