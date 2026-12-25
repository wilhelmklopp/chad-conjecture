import Shepp.Gauss.Simple

/-!
# Counting with multiplicity makes no difference for laws without atoms

For independent coefficients of one law without atoms the mean number of real zeros counted with
multiplicity (Mathlib's `Polynomial.roots`) is `expectedZeros`. So every bound for `expectedZeros` and
such laws is also a bound for the zeros with multiplicity.
-/

open MeasureTheory Finset

namespace Shepp

variable {n : ℕ}

open Polynomial in
/-- If all real zeros are simple, then counting with multiplicity gives the number of distinct zeros. -/
theorem card_roots_eq_ncard {a : Fin (n + 1) → ℝ} (h0 : a 0 ≠ 0)
    (h : ∀ x : ℝ, ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0 → Gauss.dsum a x ≠ 0) :
    (∑ l : Fin (n + 1), C (a l) * X ^ (l : ℕ)).roots.card = (realZeros a).ncard := by
  classical
  set p : ℝ[X] := ∑ l : Fin (n + 1), C (a l) * X ^ (l : ℕ) with hp
  have hev : ∀ x, p.eval x = ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) := fun x => by
    simp [hp, eval_finsetSum]
  have hp0 : p ≠ 0 := by
    intro h1
    apply h0
    have h2 := hev 0
    rw [h1, eval_zero, Fin.sum_univ_succ] at h2
    simpa using h2.symm
  have hd : ∀ x, p.derivative.eval x = Gauss.dsum a x := fun x =>
    (p.hasDerivAt x).unique (by simpa only [hev] using Gauss.hasDerivAt_sum a x)
  have hnd : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_contra h1
    have h2 := (one_lt_rootMultiplicity_iff_isRoot hp0).1 (not_le.1 h1)
    exact h x (by rw [← hev]; exact h2.1) (by rw [← hd]; exact h2.2)
  have hset : realZeros a = (p.roots.toFinset : Set ℝ) := by
    ext x
    rw [mem_coe, Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, hev]
    rfl
  rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnd]

/-- **Multiplicity.** For a law without atoms the mean number of real zeros counted with multiplicity
is the mean number of distinct real zeros. -/
theorem integral_card_roots_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0)
    (n : ℕ) :
    ∫ a : Fin (n + 1) → ℝ, ((∑ l : Fin (n + 1),
        Polynomial.C (a l) * Polynomial.X ^ (l : ℕ)).roots.card : ℝ) ∂(Measure.pi fun _ => μ)
      = expectedZeros μ n := by
  have : NullSingletonClass μ := ⟨hatom⟩
  refine integral_congr_ae ?_
  filter_upwards [Gauss.ae_simple (n := n) μ, Gauss.ae_eval_ne_zero (n := n) μ 0] with a h1 h2
  have h0 : a 0 ≠ 0 := by
    intro h
    apply h2
    rw [Fin.sum_univ_succ]
    simp [h]
  exact_mod_cast card_roots_eq_ncard h0 h1

end Shepp
