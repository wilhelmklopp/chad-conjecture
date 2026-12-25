import Mathlib

/-!
# Two linear forms in independent Gaussian variables have opposite signs with small probability

`A = ∑ a j * p j` and `B = ∑ a j * q j` with independent centred Gaussian `a j` of one variance. If
`⟨p, q⟩ > 0` and `|p|² |q|² ≤ (1 + s²) ⟨p, q⟩²`, then `P(A B < 0) ≤ s / π`. This replaces the
Kac–Rice formula: `B = c A + C` with `C` independent of `A`, and for `C = y` the variable `A` must
lie in an interval of length `|y| / c`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace Shepp.Gauss

variable {N : ℕ}

/-- The density of a centred Gaussian law is at most its value at `0`. -/
theorem gaussianReal_le_volume {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ) :
    gaussianReal 0 v s ≤ ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹) * volume s := by
  rw [gaussianReal_apply 0 hv]
  calc ∫⁻ x in s, gaussianPDF 0 v x ≤ ∫⁻ _ in s, ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹) := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal_def]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        have : 0 ≤ (x - 0) ^ 2 / (2 * (v : ℝ)) := by positivity
        rw [neg_div]; linarith
    _ = _ := by rw [setLIntegral_const]

/-- For fixed `y`, the probability that `x` and `c x + y` have opposite signs. -/
theorem gaussianReal_opposite {v : ℝ≥0} (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    gaussianReal 0 v {x | x * (c * x + y) < 0}
      ≤ ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹ / c) * ENNReal.ofReal |y| := by
  have hsub : {x | x * (c * x + y) < 0} ⊆ Set.uIcc 0 (-y / c) := by
    intro x hx
    have hx' : x * (c * x + y) < 0 := hx
    have h1 : c * (x * (x - -y / c)) < 0 := by
      have : c * (x * (x - -y / c)) = x * (c * x + y) := by field_simp; ring
      rwa [this]
    have h2 : x * (x - -y / c) < 0 := by
      by_contra h
      exact absurd h1 (not_lt.2 (mul_nonneg hc.le (not_lt.1 h)))
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.1 h2 with h | h
    · exact Or.inl ⟨h.1.le, by linarith [h.2]⟩
    · exact Or.inr ⟨by linarith [h.2], h.1.le⟩
  refine (measure_mono hsub).trans ((gaussianReal_le_volume hv _).trans (le_of_eq ?_))
  rw [Real.volume_interval, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [sub_zero, abs_div, abs_neg, abs_of_pos hc]
  ring

/-- The mean absolute value of a centred Gaussian variable. -/
theorem lintegral_abs_gaussianReal (w : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal |y| ∂(gaussianReal 0 w) = ENNReal.ofReal (√(2 * w / Real.pi)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' : (0 : ℝ) < w := by positivity
  have hint : Integrable (fun y : ℝ => |y|) (gaussianReal 0 w) :=
    ((memLp_id_gaussianReal 1).integrable (by simp)).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => abs_nonneg y)]
  congr 1
  rw [integral_gaussianReal_eq_integral_smul hw]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 w x • |x|
      = (√(2 * Real.pi * w))⁻¹ * (|x| * Real.exp (-(2 * (w : ℝ))⁻¹ * |x| ^ 2)) := by
    intro x
    rw [gaussianPDFReal_def, smul_eq_mul, sq_abs]
    simp only [sub_zero]
    rw [show -x ^ 2 / (2 * (w : ℝ)) = -(2 * (w : ℝ))⁻¹ * x ^ 2 by field_simp]
    ring
  simp only [h1]
  rw [integral_const_mul, integral_comp_abs (f := fun x => x * Real.exp (-(2 * (w : ℝ))⁻¹ * x ^ 2))]
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := (2 * (w : ℝ))⁻¹)
    (by norm_num) (by norm_num) (by positivity)
  norm_num at h2
  simp only [Real.rpow_neg_one, neg_mul] at h2 ⊢
  norm_num at h2 ⊢
  rw [h2]
  have h3 : √(w : ℝ) * √(w : ℝ) = w := Real.mul_self_sqrt hw'.le
  have h4 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have h5 : 0 < √(w : ℝ) := Real.sqrt_pos.2 hw'
  have h6 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  nlinarith [h3, h4]

/-- The common law of the coefficients. -/
noncomputable abbrev nu (N : ℕ) (v : ℝ≥0) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N => gaussianReal 0 v

theorem hasGaussianLaw_coords (v : ℝ≥0) : HasGaussianLaw (fun a : Fin N → ℝ => a) (nu N v) := by
  have h1 : ∀ i : Fin N, HasGaussianLaw (fun a : Fin N → ℝ => a i) (nu N v) := fun i => by
    have h1 : (nu N v).map (fun a : Fin N → ℝ => a i) = gaussianReal 0 v :=
      (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 v) i).map_eq
    have : IsGaussian ((nu N v).map (fun a : Fin N → ℝ => a i)) := by rw [h1]; infer_instance
    exact IsGaussian.hasGaussianLaw (measurable_pi_apply i).aemeasurable
  exact iIndepFun.hasGaussianLaw h1 (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id)

theorem covariance_coords (v : ℝ≥0) (i j : Fin N) :
    cov[fun a : Fin N → ℝ => a i, fun a => a j; nu N v] = if i = j then (v : ℝ) else 0 := by
  have hL : ∀ i, MemLp (fun a : Fin N → ℝ => a i) 2 (nu N v) := fun i =>
    ((hasGaussianLaw_coords v).eval i).memLp_two
  split_ifs with h
  · subst h
    rw [covariance_self (measurable_pi_apply i).aemeasurable]
    have h1 := measurePreserving_eval (fun _ : Fin N => gaussianReal 0 v) i
    have h2 := variance_map (μ := nu N v) (Y := fun a : Fin N → ℝ => a i) (X := id)
      (by fun_prop) (measurable_pi_apply i).aemeasurable
    have h3 : (nu N v).map (fun a : Fin N → ℝ => a i) = gaussianReal 0 v := h1.map_eq
    rw [h3, variance_id_gaussianReal] at h2
    exact h2.symm
  · have h1 : iIndepFun (fun (i : Fin N) (a : Fin N → ℝ) => a i) (nu N v) :=
      iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
    exact (h1.indepFun h).covariance_eq_zero (hL i) (hL j)

/-- The linear form with coefficients `p`. -/
def lin (p a : Fin N → ℝ) : ℝ := ∑ j, a j * p j

theorem covariance_lin (v : ℝ≥0) (p q : Fin N → ℝ) :
    cov[lin p, lin q; nu N v] = v * ∑ j, p j * q j := by
  have hL : ∀ (p : Fin N → ℝ) i, MemLp (fun a : Fin N → ℝ => a i * p i) 2 (nu N v) := fun p i =>
    ((hasGaussianLaw_coords v).eval i).memLp_two.mul_const _
  have h := covariance_fun_sum_fun_sum (μ := nu N v) (X := fun i (a : Fin N → ℝ) => a i * p i)
    (Y := fun i (a : Fin N → ℝ) => a i * q i) (hL p) (hL q)
  refine h.trans ?_
  simp only [covariance_mul_const_left, covariance_mul_const_right, covariance_coords, ite_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem hasGaussianLaw_pair (v : ℝ≥0) (p q : Fin N → ℝ) :
    HasGaussianLaw (fun a : Fin N → ℝ => (lin p a, lin q a)) (nu N v) := by
  have h := (hasGaussianLaw_coords (N := N) v).map_fun
    (ContinuousLinearMap.prod (∑ j, (ContinuousLinearMap.proj (R := ℝ) j).smulRight (p j))
      (∑ j, (ContinuousLinearMap.proj (R := ℝ) j).smulRight (q j)))
  convert h using 2 with a
  simp [lin]

theorem map_lin (v : ℝ≥0) (p : Fin N → ℝ) :
    (nu N v).map (lin p) = gaussianReal 0 (v * Real.toNNReal (∑ j, p j * p j)) := by
  have h := (hasGaussianLaw_pair v p p).fst
  have h0 : ∫ a, lin p a ∂(nu N v) = 0 := by
    unfold lin
    rw [integral_finsetSum _ fun j _ =>
      (((hasGaussianLaw_coords v).eval j).integrable.mul_const (p j))]
    refine sum_eq_zero fun j _ => ?_
    rw [integral_mul_const]
    have h1 := measurePreserving_eval (fun _ : Fin N => gaussianReal 0 v) j
    have h2 := integral_map (μ := nu N v) (φ := fun a : Fin N → ℝ => a j) (f := fun y => y)
      (measurable_pi_apply j).aemeasurable (by fun_prop)
    have h3 : (nu N v).map (fun a : Fin N → ℝ => a j) = gaussianReal 0 v := h1.map_eq
    rw [h3, integral_id_gaussianReal] at h2
    rw [← h2, zero_mul]
  have hm : Measurable (lin p) := by unfold lin; fun_prop
  rw [h.map_eq_gaussianReal, h0, ← covariance_self hm.aemeasurable, covariance_lin]
  congr 1
  rw [Real.toNNReal_mul (NNReal.coe_nonneg v), Real.toNNReal_coe]

/-- **Opposite signs.** The bound with the sharp constant `1 / π`. -/
theorem measure_opposite_le {v : ℝ≥0} (hv : v ≠ 0) (p q : Fin N → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hpq : 0 < ∑ j, p j * q j)
    (h : (∑ j, p j * p j) * (∑ j, q j * q j) ≤ (1 + s ^ 2) * (∑ j, p j * q j) ^ 2) :
    nu N v {a | lin p a * lin q a < 0} ≤ ENNReal.ofReal (s / Real.pi) := by
  set P := ∑ j, p j * p j with hP
  set Q := ∑ j, q j * q j with hQ
  set D := ∑ j, p j * q j with hD
  have hP0 : 0 < P := by
    rcases (sum_nonneg fun j _ => mul_self_nonneg (p j)).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have h2 : ∀ j, p j = 0 := fun j => by
        have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (p j)).1 h1.symm j (mem_univ j)
        exact mul_self_eq_zero.1 this
      simp [hD, h2] at hpq
  set c := D / P with hc
  have hc0 : 0 < c := div_pos hpq hP0
  set r : Fin N → ℝ := fun j => q j - c * p j with hr
  have hpr : ∑ j, p j * r j = 0 := by
    have : ∑ j, p j * r j = D - c * P := by
      rw [hD, hP, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [hr]; ring
    rw [this, hc]; field_simp; ring
  have hrr : ∑ j, r j * r j = Q - D ^ 2 / P := by
    have : ∑ j, r j * r j = Q - 2 * c * D + c ^ 2 * P := by
      rw [hD, hP, hQ, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [hr]; ring
    rw [this, hc]; field_simp; ring
  have hR0 : 0 ≤ ∑ j, r j * r j := sum_nonneg fun j _ => mul_self_nonneg _
  have hB : ∀ a, lin q a = c * lin p a + lin r a := by
    intro a
    unfold lin
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [hr]; ring
  have hind : IndepFun (lin p) (lin r) (nu N v) :=
    (hasGaussianLaw_pair v p r).indepFun_of_covariance_eq_zero (by rw [covariance_lin, hpr, mul_zero])
  have hmp : Measurable (lin p) := by unfold lin; fun_prop
  have hmr : Measurable (lin r) := by unfold lin; fun_prop
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hmp.aemeasurable hmr.aemeasurable).1 hind
  set vp : ℝ≥0 := v * Real.toNNReal P with hvp
  set vr : ℝ≥0 := v * Real.toNNReal (∑ j, r j * r j) with hvr
  have hvp0 : vp ≠ 0 := mul_ne_zero hv (by rw [Ne, Real.toNNReal_eq_zero]; linarith)
  have hvpr : (vp : ℝ) = v * P := by rw [hvp, NNReal.coe_mul, Real.coe_toNNReal _ hP0.le]
  have hvrr : (vr : ℝ) = v * ∑ j, r j * r j := by rw [hvr, NNReal.coe_mul, Real.coe_toNNReal _ hR0]
  have hS : MeasurableSet {z : ℝ × ℝ | z.1 * (c * z.1 + z.2) < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hset : {a | lin p a * lin q a < 0}
      = (fun a => (lin p a, lin r a)) ⁻¹' {z : ℝ × ℝ | z.1 * (c * z.1 + z.2) < 0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hB]
  have hv' : (0 : ℝ) < v := by positivity
  calc nu N v {a | lin p a * lin q a < 0}
      = ((gaussianReal 0 vp).prod (gaussianReal 0 vr)) {z : ℝ × ℝ | z.1 * (c * z.1 + z.2) < 0} := by
        rw [hset, ← Measure.map_apply (hmp.prodMk hmr) hS, hjoint, map_lin, map_lin]
    _ = ∫⁻ y, gaussianReal 0 vp {x | x * (c * x + y) < 0} ∂(gaussianReal 0 vr) := by
        rw [Measure.prod_apply_symm hS]; rfl
    _ ≤ ∫⁻ y, ENNReal.ofReal ((√(2 * Real.pi * vp))⁻¹ / c) * ENNReal.ofReal |y|
          ∂(gaussianReal 0 vr) := lintegral_mono fun y => gaussianReal_opposite hvp0 hc0 y
    _ = ENNReal.ofReal ((√(2 * Real.pi * vp))⁻¹ / c * √(2 * vr / Real.pi)) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_abs_gaussianReal,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (s / Real.pi) := by
        refine ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq' ?_ (by positivity)).2
        have e1 : √(2 * Real.pi * vp) ^ 2 = 2 * Real.pi * vp := Real.sq_sqrt (by positivity)
        have e2 : √(2 * vr / Real.pi) ^ 2 = 2 * vr / Real.pi := Real.sq_sqrt (by positivity)
        have e3 : ((√(2 * Real.pi * vp))⁻¹ / c * √(2 * vr / Real.pi)) ^ 2
            = (P * Q - D ^ 2) / D ^ 2 / Real.pi ^ 2 := by
          rw [mul_pow, div_pow, inv_pow, e1, e2, hvpr, hvrr, hrr, hc]
          have := Real.pi_pos.ne'
          have := hP0.ne'
          have := hpq.ne'
          field_simp
        rw [e3, div_pow]
        gcongr
        rw [div_le_iff₀ (by positivity)]
        linarith

end Shepp.Gauss
