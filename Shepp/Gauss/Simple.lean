import Shepp.Measurability

/-!
# Polynomials with independent coefficients without atoms have simple zeros almost surely

If all coefficients but `a 0` are fixed, then a double zero makes `-a 0` a critical value of a
polynomial, and a polynomial has only finitely many critical values.
-/

open MeasureTheory Finset

namespace Shepp.Gauss

variable {n : ℕ}

/-- The derivative of `∑ a l * x ^ l`. -/
def dsum (a : Fin (n + 1) → ℝ) (x : ℝ) : ℝ := ∑ l : Fin (n + 1), a l * ((l : ℕ) * x ^ ((l : ℕ) - 1))

theorem hasDerivAt_sum (a : Fin (n + 1) → ℝ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ l : Fin (n + 1), a l * x ^ (l : ℕ)) (dsum a x) x :=
  HasDerivAt.fun_sum fun l _ => (hasDerivAt_pow (l : ℕ) x).const_mul (a l)

/-- A polynomial has finitely many critical values. -/
theorem finite_critical_values (p : Polynomial ℝ) :
    ((fun x => p.eval x) '' {x | p.derivative.eval x = 0}).Finite := by
  classical
  by_cases h : p.derivative = 0
  · have h1 := Polynomial.eq_C_of_derivative_eq_zero h
    refine (Set.finite_singleton (p.coeff 0)).subset ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Set.mem_singleton_iff]
    conv_lhs => rw [h1]
    simp
  · refine Set.Finite.image _ ((p.derivative.roots.toFinset.finite_toSet).subset fun x hx => ?_)
    rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h]
    exact hx

theorem measurableSet_double : MeasurableSet {a : Fin (n + 1) → ℝ | ∃ x : ℝ,
    ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0 ∧ dsum a x = 0} := by
  have h : {a : Fin (n + 1) → ℝ | ∃ x : ℝ, ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0 ∧ dsum a x = 0}
      = ⋃ m : ℕ, Prod.fst '' {z : (Fin (n + 1) → ℝ) × Set.Icc (-(m : ℝ)) m |
        ∑ l : Fin (n + 1), z.1 l * (z.2 : ℝ) ^ (l : ℕ) = 0 ∧ dsum z.1 z.2 = 0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨m, hm⟩ := exists_nat_ge |x|
      exact ⟨m, ⟨a, ⟨x, abs_le.1 hm⟩⟩, hx, rfl⟩
    · rintro ⟨m, ⟨a', x⟩, hx, rfl⟩
      exact ⟨x, hx⟩
  rw [h]
  refine .iUnion fun m => (isClosedMap_fst_of_compactSpace _ ?_).measurableSet
  refine (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by unfold dsum; fun_prop) continuous_const)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- Almost surely all real zeros are simple. -/
theorem ae_simple : ∀ᵐ a ∂(Measure.pi fun _ : Fin (n + 1) => μ),
    ∀ x : ℝ, ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0 → dsum a x ≠ 0 := by
  set B : Set (Fin (n + 1) → ℝ) := {a | ∃ x : ℝ,
    ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0 ∧ dsum a x = 0} with hB
  have hBm : MeasurableSet B := measurableSet_double
  suffices h : (Measure.pi fun _ : Fin (n + 1) => μ) B = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with a ha x h0 h1
    exact ha ⟨x, h0, h1⟩
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← hmp.measure_preimage hBm.nullMeasurableSet, Measure.prod_apply_symm (hmp.measurable hBm)]
  refine (lintegral_congr fun y => ?_).trans lintegral_zero
  set p : Polynomial ℝ := -∑ j : Fin n, Polynomial.C (y j) * Polynomial.X ^ ((j : ℕ) + 1) with hp
  refine measure_mono_null ?_ ((finite_critical_values p).measure_zero μ)
  rintro s ⟨x, h1, h2⟩
  rw [Fin.sum_univ_succ] at h1
  unfold dsum at h2
  rw [Fin.sum_univ_succ] at h2
  have h1' : s * x ^ 0 + ∑ j : Fin n, y j * x ^ ((j : ℕ) + 1) = 0 := h1
  have h2' : s * (((0 : ℕ) : ℝ) * x ^ (0 - 1)) + ∑ j : Fin n, y j * (((j : ℕ) + 1 : ℕ) * x ^ (j : ℕ)) = 0 := h2
  refine ⟨x, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, hp, Polynomial.derivative_neg, Polynomial.eval_neg,
      Polynomial.derivative_sum, Polynomial.eval_finsetSum, Polynomial.derivative_C_mul_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Nat.add_sub_cancel]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add] at h2'
    rw [neg_eq_zero, ← h2']
    exact sum_congr rfl fun j _ => by ring
  · simp only [hp, Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [pow_zero, mul_one] at h1'
    linarith

/-- Almost surely a given point is not a zero. -/
theorem ae_eval_ne_zero (x : ℝ) : ∀ᵐ a ∂(Measure.pi fun _ : Fin (n + 1) => μ),
    ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) ≠ 0 := by
  have hBm : MeasurableSet {a : Fin (n + 1) → ℝ | ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  suffices h : (Measure.pi fun _ : Fin (n + 1) => μ)
      {a : Fin (n + 1) → ℝ | ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0} = 0 from
    measure_eq_zero_iff_ae_notMem.1 h
  rw [← hmp.measure_preimage hBm.nullMeasurableSet, Measure.prod_apply_symm (hmp.measurable hBm)]
  refine (lintegral_congr fun y => ?_).trans lintegral_zero
  refine Set.Subsingleton.measure_zero ?_ μ
  intro s hs s' hs'
  have h1 : ∑ l : Fin (n + 1), (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm (s, y) l
      * x ^ (l : ℕ) = 0 := hs
  have h2 : ∑ l : Fin (n + 1), (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm (s', y) l
      * x ^ (l : ℕ) = 0 := hs'
  rw [Fin.sum_univ_succ] at h1 h2
  have h1' : s * x ^ 0 + ∑ j : Fin n, y j * x ^ ((j : ℕ) + 1) = 0 := h1
  have h2' : s' * x ^ 0 + ∑ j : Fin n, y j * x ^ ((j : ℕ) + 1) = 0 := h2
  rw [pow_zero, mul_one] at h1' h2'
  linarith

end Shepp.Gauss
