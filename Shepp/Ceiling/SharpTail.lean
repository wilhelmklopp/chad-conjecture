import Shepp.Ceiling.SharpBasic
import Mathlib.Probability.Moments.SubGaussian

/-!
# The lower tail of a linear permutation statistic

Products of decreasing functions of the values of a random permutation are negatively correlated.
With Hoeffding's lemma this bounds the exponential moments of a linear permutation statistic.
-/

open MeasureTheory Finset

namespace Shepp

variable {m : ℕ}

namespace Sharp

theorem perm_prod_le (f : Fin m → ℝ → ℝ) (hf0 : ∀ i z, 0 ≤ f i z) (hf : ∀ i, Antitone (f i))
    (e : Fin m → ℝ) (S : Finset (Fin m)) :
    avgPerm (fun σ => ∏ i ∈ S, f i (e (σ i))) ≤ ∏ i ∈ S, ((∑ l, f i (e l)) / m) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Insertion.avgPerm_const]
  | insert i S hi ih =>
    have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
    simp only [prod_insert hi]
    set P : Equiv.Perm (Fin m) → ℝ := fun σ => ∏ j ∈ S, f j (e (σ j)) with hP
    have hP0 : ∀ σ, 0 ≤ P σ := fun σ => prod_nonneg fun j _ => hf0 _ _
    set H : Fin m → ℝ := fun l => ∑ σ : Equiv.Perm (Fin m), if σ i = l then P σ else 0 with hH
    have hmono : ∀ l l', e l ≤ e l' → H l ≤ H l' := by
      intro l l' hll
      rw [hH]
      show ∑ σ : Equiv.Perm (Fin m), (if σ i = l then P σ else 0)
        ≤ ∑ σ : Equiv.Perm (Fin m), if σ i = l' then P σ else 0
      rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap l l'))
        (fun σ : Equiv.Perm (Fin m) => if σ i = l' then P σ else 0)]
      refine sum_le_sum fun σ _ => ?_
      show (if σ i = l then P σ else 0)
        ≤ if (Equiv.swap l l' * σ) i = l' then P (Equiv.swap l l' * σ) else 0
      by_cases h : σ i = l
      · rw [ite_eq_left h, ite_eq_left (by rw [Equiv.Perm.mul_apply, h, Equiv.swap_apply_left])]
        rw [hP]
        refine Finset.prod_le_prod₀ (fun j _ => hf0 _ _) fun j hj => ?_
        have hji : j ≠ i := fun h2 => hi (h2 ▸ hj)
        have h1 : σ j ≠ l := fun h2 => hji (σ.injective (h2.trans h.symm))
        simp only [Equiv.Perm.mul_apply]
        by_cases h3 : σ j = l'
        · rw [h3, Equiv.swap_apply_right]
          exact hf j hll
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h3]
      · rw [ite_eq_right h]
        split_ifs
        · exact hP0 _
        · exact le_rfl
    have hanti : Antivary (fun l => f i (e l)) H := by
      intro l l' hlt
      have : e l ≤ e l' := by
        by_contra hc
        exact absurd (hmono l' l (not_le.1 hc).le) (not_le.2 hlt)
      exact hf i this
    have hC := hanti.card_mul_sum_le_sum_mul_sum
    rw [Fintype.card_fin] at hC
    have e1 : ∑ l, f i (e l) * H l = ∑ σ : Equiv.Perm (Fin m), f i (e (σ i)) * P σ := by
      rw [hH]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    have e2 : ∑ l, H l = ∑ σ, P σ := by
      rw [hH, sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      simp
    rw [e1, e2] at hC
    have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hg0 : 0 ≤ (∑ l, f i (e l)) / m := div_nonneg (sum_nonneg fun _ _ => hf0 _ _) hm.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hg0)
    unfold avgPerm
    rw [div_mul_div_comm, div_le_div_iff₀ hF (by positivity)]
    nlinarith

/-- Hoeffding's lemma for the uniform law on a finite set. -/
theorem hoeffding_fin (hm : 1 ≤ m) (z : Fin m → ℝ) {R : ℝ} (hR : 0 ≤ R) (h0 : ∀ l, 0 ≤ z l)
    (h1 : ∀ l, z l ≤ R) (t : ℝ) :
    (∑ l, Real.exp (t * (z l - (∑ k, z k) / m))) / m ≤ Real.exp (R ^ 2 * t ^ 2 / 8) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set μ : Measure (Fin m) := (m : ENNReal)⁻¹ • Measure.count with hμ
  have hint : ∀ g : Fin m → ℝ, ∫ l, g l ∂μ = (∑ l, g l) / m := fun g => by
    rw [hμ, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, div_eq_inv_mul]
  have hp : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, smul_apply, Measure.count_univ, smul_eq_mul]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by simp; omega) (by simp)
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := z) (a := 0) (b := R)
    (measurable_of_finite z).aemeasurable (Filter.Eventually.of_forall fun l => ⟨h0 l, h1 l⟩)).mgf_le t
  rw [ProbabilityTheory.mgf, hint, hint] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  push_cast
  rw [sub_zero, Real.norm_of_nonneg hR]
  ring

/-- The exponential moments of a linear permutation statistic with nonnegative coefficients. -/
theorem exp_moment_le (hm : 1 ≤ m) (e a : Fin m → ℝ) {R lam : ℝ} (hR : 0 ≤ R) (he0 : ∀ l, 0 ≤ e l)
    (heR : ∀ l, e l ≤ R) (ha : ∀ i, 0 ≤ a i) (hl : 0 ≤ lam) :
    avgPerm (fun σ => Real.exp (-lam * ∑ i, a i * (e (σ i) - (∑ k, e k) / m)))
      ≤ Real.exp (R ^ 2 * lam ^ 2 / 8 * ∑ i, a i ^ 2) := by
  have h := perm_prod_le (fun i z => Real.exp (-lam * a i * (z - (∑ k, e k) / m)))
    (fun i z => (Real.exp_pos _).le) (fun i z w hzw => by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ lam * a i := mul_nonneg hl (ha i)
      nlinarith) e univ
  have e1 : (fun σ : Equiv.Perm (Fin m) => ∏ i, Real.exp (-lam * a i * (e (σ i) - (∑ k, e k) / m)))
      = fun σ => Real.exp (-lam * ∑ i, a i * (e (σ i) - (∑ k, e k) / m)) := by
    funext σ
    rw [← Real.exp_sum, mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
  rw [e1] at h
  refine h.trans ?_
  have h2 : Real.exp (R ^ 2 * lam ^ 2 / 8 * ∑ i, a i ^ 2)
      = ∏ i, Real.exp (R ^ 2 * (-lam * a i) ^ 2 / 8) := by
    rw [← Real.exp_sum, mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
  rw [h2]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => hoeffding_fin hm e hR he0 heR _
  exact div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _)

/-- A variable with a Gaussian upper bound for one exponential moment, on an event. -/
theorem avg_event_le (X I : Equiv.Perm (Fin m) → ℝ) {c l : ℝ} (hc : 0 < c) (hl : 0 < l)
    (hI : ∀ σ, I σ = 0 ∨ I σ = 1)
    (hX : avgPerm (fun σ => Real.exp (l / c * X σ)) ≤ Real.exp (l ^ 2 / 2)) :
    avgPerm (fun σ => I σ * X σ) ≤ c * l * avgPerm I + c / l * Real.exp (-(l ^ 2 / 2)) := by
  have h1 : ∀ σ, I σ * X σ ≤ c * l * I σ + c / l * Real.exp (-l ^ 2) * Real.exp (l / c * X σ) := by
    intro σ
    have hp : 0 ≤ c / l * Real.exp (-l ^ 2) * Real.exp (l / c * X σ) := by positivity
    rcases hI σ with h | h <;> rw [h]
    · linarith
    · have h2 := Real.add_one_le_exp (l / c * X σ - l ^ 2)
      have h3 : c / l * Real.exp (-l ^ 2) * Real.exp (l / c * X σ)
          = c / l * Real.exp (l / c * X σ - l ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
      rw [h3]
      have h4 : c / l * (l / c * X σ - l ^ 2 + 1) ≤ c / l * Real.exp (l / c * X σ - l ^ 2) := by
        gcongr
      have h5 : c / l * (l / c * X σ - l ^ 2 + 1) = X σ - c * l + c / l := by field_simp
      have : 0 < c / l := by positivity
      linarith
  refine (Insertion.avgPerm_mono h1).trans ?_
  rw [Insertion.avgPerm_add, Insertion.avgPerm_const_mul, Insertion.avgPerm_const_mul]
  have h2 : c / l * Real.exp (-l ^ 2) * avgPerm (fun σ => Real.exp (l / c * X σ))
      ≤ c / l * Real.exp (-l ^ 2) * Real.exp (l ^ 2 / 2) := by gcongr
  have h3 : c / l * Real.exp (-l ^ 2) * Real.exp (l ^ 2 / 2) = c / l * Real.exp (-(l ^ 2 / 2)) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have e : avgPerm (fun σ => I σ) = avgPerm I := rfl
  linarith

end Sharp

end Shepp
