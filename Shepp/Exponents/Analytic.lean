import Shepp.Exponents.Basic
import Shepp.Ceiling.DensityBound

/-!
# Density and absolute moments of `∑ c j * u j`

With `s ^ 2 = ∑ c j ^ 2`: the density is at most `0.7693 / s`, and `E |∑ c j * u j|` lies between
`0.45 * s` and `0.578 * s`. The characteristic function `∏ sinc (t * c j)` is at most
`exp (-t ^ 2 / 6)` near `0` and small further out. The lower bound for the mean of `|x|` compares `|x|`
with a triangle wave.
-/

open MeasureTheory Finset

namespace Shepp

variable {m N : ℕ}

namespace Analytic

open Real Filter Topology FourierTransform

/-! ### The characteristic function -/

/-- The characteristic function of `∑ c j * u j`. -/
noncomputable def chf (c : Fin N → ℝ) (t : ℝ) : ℝ := ∏ j, sinc (t * c j)

theorem continuous_chf (c : Fin N → ℝ) : Continuous (chf c) := by
  unfold chf
  exact continuous_finsetProd _ fun j _ => Real.continuous_sinc.comp (by fun_prop)

theorem chf_abs (c : Fin N → ℝ) (t : ℝ) : chf c |t| = chf c t := by
  rcases abs_choice t with h | h
  · rw [h]
  · rw [h]
    exact prod_congr rfl fun j _ => by rw [neg_mul, sinc_neg]

theorem chf_gauss {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) {ρ t : ℝ} (hρ : ∀ j, c j ≤ ρ)
    (hsum : ∑ j, c j ^ 2 = 1) (ht0 : 0 ≤ t) (ht : t * ρ ≤ π) :
    0 ≤ chf c t ∧ chf c t ≤ exp (-(t ^ 2 / 6)) := by
  have hb : ∀ j, 0 ≤ sinc (t * c j) ∧ sinc (t * c j) ≤ exp (-((t * c j) ^ 2 / 6)) := fun j =>
    DensityBound.sinc_bounds (by
      rw [abs_of_nonneg (mul_nonneg ht0 (hc j).le)]
      exact (mul_le_mul_of_nonneg_left (hρ j) ht0).trans ht)
  refine ⟨prod_nonneg fun j _ => (hb j).1, ?_⟩
  calc chf c t ≤ ∏ j, exp (-((t * c j) ^ 2 / 6)) :=
        Finset.prod_le_prod₀ (fun j _ => (hb j).1) fun j _ => (hb j).2
    _ = exp (-(t ^ 2 / 6)) := by
        rw [← Real.exp_sum]
        congr 1
        calc ∑ j, -((t * c j) ^ 2 / 6) = ∑ j, (-(t ^ 2 / 6)) * c j ^ 2 :=
              sum_congr rfl fun j _ => by ring
          _ = _ := by rw [← mul_sum, hsum, mul_one]

theorem chf_tail {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ : ∀ j, c j ≤ ρ)
    (hsum : ∑ j, c j ^ 2 = 1) (ht : π ≤ t * ρ) :
    |chf c t| ≤ exp (-(1 / ρ ^ 2 * log (t * ρ))) := by
  have hb : ∀ j, |sinc (t * c j)| ≤ exp (-((c j / ρ) ^ 2 * log (t * ρ))) := by
    intro j
    have := DensityBound.abs_sinc_tail (R := t * ρ) (q := c j / ρ) ht (div_pos (hc j) hρ0)
      ((div_le_one hρ0).2 (hρ j))
    rwa [show t * ρ * (c j / ρ) = t * c j by field_simp] at this
  unfold chf
  rw [abs_prod]
  calc _ ≤ ∏ j, exp (-((c j / ρ) ^ 2 * log (t * ρ))) :=
        Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hb j
    _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        calc ∑ j, -((c j / ρ) ^ 2 * log (t * ρ)) = ∑ j, (-(1 / ρ ^ 2 * log (t * ρ))) * c j ^ 2 :=
              sum_congr rfl fun j _ => by ring
          _ = _ := by rw [← mul_sum, hsum, mul_one]

/-- The part of the bound for large argument, for entries up to `13 / 20`. -/
noncomputable def tailA (r : ℝ) : ℝ :=
  (Set.Ioi (20 / 13 * π)).indicator (fun r => (13 / 20 * r) ^ (-(59 / 25) : ℝ)) r

theorem chf_le_majorant {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hρ : ∀ j, c j ≤ 13 / 20)
    (hsum : ∑ j, c j ^ 2 = 1) (t : ℝ) : |chf c t| ≤ exp (-(1 / 6) * t ^ 2) + tailA |t| := by
  have hπ := Real.pi_gt_three
  rw [← chf_abs]
  have ht := abs_nonneg t
  have h0 : 0 ≤ tailA |t| := Set.indicator_apply_nonneg fun _ => by positivity
  rcases le_or_gt |t| (20 / 13 * π) with h | h
  · have hb := chf_gauss hc hρ hsum ht (by linarith)
    rw [abs_of_nonneg hb.1]
    rw [sq_abs, show -(t ^ 2 / 6) = -(1 / 6) * t ^ 2 by ring] at hb
    linarith [hb.2]
  · have ht0 : 0 < |t| := by linarith
    have hb := chf_tail hc (by norm_num) hρ hsum (t := |t|) (by linarith)
    have hlog : 0 ≤ log (|t| * (13 / 20)) := Real.log_nonneg (by linarith)
    have h1 : exp (-(1 / (13 / 20) ^ 2 * log (|t| * (13 / 20)))) ≤ tailA |t| := by
      rw [tailA, Set.indicator_of_mem (Set.mem_Ioi.2 h), Real.rpow_def_of_pos (by positivity),
        mul_comm (13 / 20 : ℝ)]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    linarith [Real.exp_pos (-(1 / 6) * t ^ 2)]

theorem integral_tailA : ∫ t : ℝ, tailA |t| = 1000 / 442 * π ^ (-(34 / 25) : ℝ) := by
  have hπ := Real.pi_pos
  rw [integral_comp_abs (f := tailA)]
  have h1 : ∫ x in Set.Ioi (0 : ℝ), tailA x
      = ∫ x in Set.Ioi (20 / 13 * π), (13 / 20 * x) ^ (-(59 / 25) : ℝ) := by
    simp only [tailA]
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_of_le_right (by positivity)]
  rw [h1, integral_comp_mul_left_Ioi (fun x : ℝ => x ^ (-(59 / 25) : ℝ)) _ (by norm_num),
    show 13 / 20 * (20 / 13 * π) = π by ring, integral_Ioi_rpow_of_lt (by norm_num) hπ,
    show (-(59 / 25) + 1 : ℝ) = -(34 / 25) by norm_num, smul_eq_mul]
  ring

theorem integrable_tailA : Integrable fun t : ℝ => tailA |t| := by
  by_contra h
  have h1 := integral_undef h
  rw [integral_tailA] at h1
  have := Real.pi_pos
  exact absurd h1 (by positivity)

theorem integrable_majorantA : Integrable fun t : ℝ => exp (-(1 / 6) * t ^ 2) + tailA |t| :=
  (integrable_exp_neg_mul_sq (by norm_num)).add integrable_tailA

theorem integral_majorantA_le :
    ∫ t : ℝ, (exp (-(1 / 6) * t ^ 2) + tailA |t|) ≤ 0.7693 * (2 * π) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hπ := Real.pi_pos
  rw [integral_add (integrable_exp_neg_mul_sq (by norm_num)) integrable_tailA, integral_gaussian,
    integral_tailA]
  have h3 : √(π / (1 / 6)) ≤ 4.342 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h4 : 4.73 ≤ π ^ (34 / 25 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast (π ^ (34 / 25 : ℝ)), ← Real.rpow_mul hπ.le,
      show (34 / 25 : ℝ) * (25 : ℕ) = (34 : ℕ) by norm_num, Real.rpow_natCast]
    calc (4.73 : ℝ) ^ 25 ≤ 3.1415 ^ 34 := by norm_num
      _ ≤ π ^ 34 := pow_le_pow_left₀ (by norm_num) h1.le _
  have h5 : π ^ (-(34 / 25) : ℝ) ≤ 1 / 4.73 := by
    rw [Real.rpow_neg hπ.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  norm_num at h3 h5 ⊢
  linarith

theorem integrable_chf {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hρ : ∀ j, c j ≤ 13 / 20)
    (hsum : ∑ j, c j ^ 2 = 1) : Integrable (chf c) :=
  integrable_majorantA.mono' (continuous_chf c).aestronglyMeasurable
    (ae_of_all _ fun t => chf_le_majorant hc hρ hsum t)

/-- Fourier inversion for the density. -/
theorem dens_inversion (hm : 1 ≤ m) {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j)
    (hint : Integrable (chf c)) (x : ℝ) :
    dens c x = (2 * π)⁻¹ * ∫ t, cos (t * x) * chf c t := by
  have hπ := Real.pi_pos
  have h2π : (2 * π) ≠ 0 := by positivity
  have hF : 𝓕 (fun x => (dens c x : ℂ)) = fun w => ((chf c (2 * π * w) : ℝ) : ℂ) :=
    funext fun w => DensityBound.fourier_dens hm hc w
  have hFi : Integrable (𝓕 fun x => (dens c x : ℂ)) := by
    rw [hF]
    exact (hint.comp_mul_left' h2π).ofReal
  have hinv : 𝓕⁻ (𝓕 fun x => (dens c x : ℂ)) x = ((dens c x : ℝ) : ℂ) :=
    (integrable_dens hc).ofReal (𝕜 := ℂ) |>.fourierInv_fourier_eq hFi (v := x)
      (Complex.continuous_ofReal.comp (continuous_dens hm hc)).continuousAt
  have h1 : dens c x = ∫ w : ℝ, cos (2 * π * w * x) * chf c (2 * π * w) := by
    have h2 := congrArg Complex.re hinv
    rw [Complex.ofReal_re, hF, Real.fourierInv_eq'] at h2
    rw [← h2, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm]
    · refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [Complex.reCLM_apply, smul_eq_mul, Complex.re_mul_ofReal,
        Complex.exp_ofReal_mul_I_re, RCLike.inner_apply, conj_trivial]
      congr 2
      ring
    · refine (hint.comp_mul_left' h2π).norm.mono' ?_ (ae_of_all _ fun w => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        have := continuous_chf c
        fun_prop
      · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  rw [h1, Measure.integral_comp_mul_left (fun t => cos (t * x) * chf c t) (2 * π), smul_eq_mul,
    abs_of_pos (by positivity)]

/-! ### Scaling -/

theorem lin_scale (c : Fin N → ℝ) (s : ℝ) (u : Fin N → ℝ) :
    lin (fun j => c j / s) u = lin c u / s := by
  simp only [lin, sum_div]
  exact sum_congr rfl fun j _ => by ring

theorem dens_scale (c : Fin (m + 1) → ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    dens (fun j => c j / s) (x / s) = dens c x * s := by
  have h : {u : Fin m → ℝ | |x / s - lin (others (fun j => c j / s) 0) u| ≤ c 0 / s}
      = {u | |x - lin (others c 0) u| ≤ c 0} := by
    ext u
    have h : lin (others (fun j => c j / s) 0) u = lin (others c 0) u / s :=
      lin_scale (others c 0) s u
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h, ← sub_div, abs_div, abs_of_pos hs,
      div_le_div_iff_of_pos_right hs]
  unfold dens
  rw [h, mul_div_assoc', div_div_eq_mul_div, div_mul_eq_mul_div]

theorem sum_scale {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) :
    ∑ j, (c j / √(∑ j, c j ^ 2)) ^ 2 = 1 := by
  have h0 : 0 < ∑ j, c j ^ 2 := sum_pos (fun j _ => pow_pos (hc j) 2) univ_nonempty
  simp only [div_pow]
  rw [← sum_div, Real.sq_sqrt h0.le, div_self h0.ne']

/-! ### Integrals over the cube -/

theorem integrable_comp_lin (c : Fin N → ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable (fun u => F (lin c u)) (cube N) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -∑ j, |c j|) (b := ∑ j, |c j|)).exists_bound_of_continuousOn
    hF.continuousOn
  refine Integrable.of_bound (hF.measurable.comp (Key.measurable_lin c)).aestronglyMeasurable C ?_
  filter_upwards [Key.ae_cube N] with u hu
  refine hC _ (abs_le.1 ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu j)

/-- Integrate over one coordinate first. -/
theorem integral_split (c : Fin (m + 1) → ℝ) (i : Fin (m + 1)) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ u, F (lin c u) ∂cube (m + 1)
      = ∫ w, (∫ x, F (c i * x + lin (others c i) w) ∂unif) ∂cube m := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unif) i
  have hfun : (fun u : Fin (m + 1) → ℝ => F (lin c u))
      = fun u => (fun p : ℝ × (Fin m → ℝ) => F (c i * p.1 + lin (others c i) p.2))
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i u) := by
    funext u
    have : lin c u = c i * u i + lin (others c i) fun j => u (i.succAbove j) := by
      simp [lin, others, Fin.sum_univ_succAbove _ i]
    rw [this]
    rfl
  have hint := integrable_comp_lin c hF
  rw [hfun] at hint
  have hint2 := (hmp.integrable_comp_emb
    (g := fun p : ℝ × (Fin m → ℝ) => F (c i * p.1 + lin (others c i) p.2))
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).measurableEmbedding).1 hint
  rw [hfun, hmp.integral_comp' (fun p : ℝ × (Fin m → ℝ) => F (c i * p.1 + lin (others c i) p.2))]
  exact integral_prod_symm _ hint2

theorem integral_unif_eq (f : ℝ → ℝ) : ∫ x, f x ∂unif = 2⁻¹ * ∫ x in (-1 : ℝ)..1, f x := by
  rw [unif, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  simp

theorem integral_unif_poly (p q r s t : ℝ) :
    ∫ x, (p + q * x + r * x ^ 2 + s * x ^ 3 + t * x ^ 4) ∂unif = p + r / 3 + t / 5 := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => p * x + q * (x ^ 2 / 2) + r * (x ^ 3 / 3) + s * (x ^ 4 / 4) + t * (x ^ 5 / 5))
      (p + q * x + r * x ^ 2 + s * x ^ 3 + t * x ^ 4) x := by
    intro x
    have h := ((((hasDerivAt_id' x).const_mul p).add
      (((hasDerivAt_pow 2 x).div_const 2).const_mul q)).add
      (((hasDerivAt_pow 3 x).div_const 3).const_mul r)).add
      (((hasDerivAt_pow 4 x).div_const 4).const_mul s) |>.add
      (((hasDerivAt_pow 5 x).div_const 5).const_mul t)
    refine h.congr_deriv ?_
    push_cast
    ring
  rw [integral_unif_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem sum_others (c : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    ∑ j, c j ^ 2 = c i ^ 2 + ∑ j, others c i j ^ 2 := Fin.sum_univ_succAbove _ i

theorem lin_sq : ∀ (N : ℕ) (c : Fin N → ℝ), ∫ u, lin c u ^ 2 ∂cube N = (∑ j, c j ^ 2) / 3
  | 0, c => by simp [lin]
  | N + 1, c => by
    rw [integral_split c 0 (F := fun x => x ^ 2) (by fun_prop), sum_others c 0]
    have h : ∀ w, ∫ x, (c 0 * x + lin (others c 0) w) ^ 2 ∂unif
        = c 0 ^ 2 / 3 + lin (others c 0) w ^ 2 := by
      intro w
      have := integral_unif_poly (lin (others c 0) w ^ 2) (2 * c 0 * lin (others c 0) w) (c 0 ^ 2) 0 0
      rw [show c 0 ^ 2 / 3 + lin (others c 0) w ^ 2
        = lin (others c 0) w ^ 2 + c 0 ^ 2 / 3 + 0 / 5 by ring, ← this]
      congr 1
      funext x
      ring
    simp only [h]
    rw [integral_add (integrable_const _) (integrable_comp_lin (others c 0) (F := fun x => x ^ 2)
      (by fun_prop)), lin_sq N]
    simp
    ring

theorem lin_four : ∀ (N : ℕ) (c : Fin N → ℝ), ∫ u, lin c u ^ 4 ∂cube N ≤ (∑ j, c j ^ 2) ^ 2 / 3
  | 0, c => by simp [lin]
  | N + 1, c => by
    rw [integral_split c 0 (F := fun x => x ^ 4) (by fun_prop), sum_others c 0]
    have h : ∀ w, ∫ x, (c 0 * x + lin (others c 0) w) ^ 4 ∂unif
        = c 0 ^ 4 / 5 + 2 * c 0 ^ 2 * lin (others c 0) w ^ 2 + lin (others c 0) w ^ 4 := by
      intro w
      have := integral_unif_poly (lin (others c 0) w ^ 4) (4 * c 0 * lin (others c 0) w ^ 3)
        (6 * c 0 ^ 2 * lin (others c 0) w ^ 2) (4 * c 0 ^ 3 * lin (others c 0) w) (c 0 ^ 4)
      rw [show c 0 ^ 4 / 5 + 2 * c 0 ^ 2 * lin (others c 0) w ^ 2 + lin (others c 0) w ^ 4
        = lin (others c 0) w ^ 4 + 6 * c 0 ^ 2 * lin (others c 0) w ^ 2 / 3 + c 0 ^ 4 / 5 by ring,
        ← this]
      congr 1
      funext x
      ring
    simp only [h]
    have i2 := integrable_comp_lin (others c 0) (F := fun x => x ^ 2) (by fun_prop)
    have i4 := integrable_comp_lin (others c 0) (F := fun x => x ^ 4) (by fun_prop)
    have j2 : Integrable (fun w => c 0 ^ 4 / 5 + 2 * c 0 ^ 2 * lin (others c 0) w ^ 2) (cube N) :=
      (integrable_const _).add (i2.const_mul _)
    rw [integral_add j2 i4,
      integral_add (integrable_const _) (i2.const_mul _), integral_const_mul, lin_sq N]
    have ih := lin_four N (others c 0)
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg (c 0 ^ 2)]

theorem integral_cos_lin (c : Fin N → ℝ) (t : ℝ) : ∫ u, cos (t * lin c u) ∂cube N = chf c t := by
  have h := congrArg Complex.re (DensityBound.integral_cexp_lin c t)
  rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm] at h
  · rw [chf, ← h]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
  · refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun u => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      have := Key.measurable_lin c
      fun_prop
    · rw [Complex.norm_exp_ofReal_mul_I]

/-! ### Mean absolute value, one large entry -/

theorem abs_unif_ge {a : ℝ} (ha : 0 < a) (V : ℝ) :
    a / 2 + V ^ 2 / (2 * a) - V ^ 4 / (32 * a ^ 3) ≤ ∫ x, |a * x + V| ∂unif := by
  rcases le_or_gt a |V| with h | h
  · have h1 : |V| ≤ ∫ x, |a * x + V| ∂unif := by
      have h2 := abs_integral_le_integral_abs (f := fun x => a * x + V) (μ := unif)
      have h3 := integral_unif_poly V a 0 0 0
      have h4 : ∫ x, (a * x + V) ∂unif = V := by
        rw [show V + 0 / 3 + 0 / 5 = V by ring] at h3
        rw [← h3]
        congr 1
        funext x
        rw [h3]
        ring
      rwa [h4] at h2
    refine le_trans ?_ h1
    rw [← sq_abs V, show V ^ 4 = |V| ^ 4 by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm]
    generalize |V| = v at h
    have key : 0 ≤ (v - 2 * a) ^ 2 * (v ^ 2 + 4 * a * (v - a)) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _)
        (mul_nonneg (by positivity) (sub_nonneg.2 h)))
    have e : v - (a / 2 + v ^ 2 / (2 * a) - v ^ 4 / (32 * a ^ 3))
        = (v - 2 * a) ^ 2 * (v ^ 2 + 4 * a * (v - a)) / (32 * a ^ 3) := by
      field_simp
      ring
    have : 0 ≤ v - (a / 2 + v ^ 2 / (2 * a) - v ^ 4 / (32 * a ^ 3)) := by
      rw [e]
      positivity
    linarith
  · obtain ⟨hl, hr⟩ := abs_lt.1 h
    have hx1 : -1 ≤ -V / a := by rw [le_div_iff₀ ha]; linarith
    have hx2 : -V / a ≤ 1 := by rw [div_le_iff₀ ha]; linarith
    have hi : ∀ p q : ℝ, IntervalIntegrable (fun x => |a * x + V|) volume p q := fun p q =>
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hd : ∀ x : ℝ, HasDerivAt (fun x => a * (x ^ 2 / 2) + V * x) (a * x + V) x := by
      intro x
      refine ((((hasDerivAt_pow 2 x).div_const 2).const_mul a).add
        ((hasDerivAt_id' x).const_mul V)).congr_deriv ?_
      push_cast
      ring
    have hii : ∀ p q : ℝ, IntervalIntegrable (fun x => a * x + V) volume p q := fun p q =>
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h1 := intervalIntegral.integral_mono_on hx1 (hii _ _).neg (hi _ _)
      fun x _ => neg_le_abs (a * x + V)
    have h2 := intervalIntegral.integral_mono_on hx2 (hii _ _) (hi _ _)
      fun x _ => le_abs_self (a * x + V)
    have e1 : ∫ x in (-1 : ℝ)..(-V / a), (-fun x => a * x + V) x
        = -∫ x in (-1 : ℝ)..(-V / a), (a * x + V) := by
      rw [← intervalIntegral.integral_neg]
      rfl
    rw [e1] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hii _ _)] at h1 h2
    rw [integral_unif_eq, ← intervalIntegral.integral_add_adjacent_intervals (hi _ (-V / a)) (hi _ _)]
    have h4 : 0 ≤ V ^ 4 / (32 * a ^ 3) := by positivity
    have e : a / 2 + V ^ 2 / (2 * a) = 2⁻¹ *
        (-(a * ((-V / a) ^ 2 / 2) + V * (-V / a) - (a * ((-1) ^ 2 / 2) + V * (-1))) +
        (a * (1 ^ 2 / 2) + V * 1 - (a * ((-V / a) ^ 2 / 2) + V * (-V / a)))) := by
      field_simp
      ring
    linarith

theorem abs_large {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1)
    {i : Fin (m + 1)} (hi : 1 / 2 ≤ c i) : 9 / 20 ≤ ∫ u, |lin c u| ∂cube (m + 1) := by
  rw [integral_split c i (F := fun x => |x|) continuous_abs]
  have ha := hc i
  have hs := sum_others c i
  rw [hsum] at hs
  have hS : ∑ j, others c i j ^ 2 = 1 - c i ^ 2 := by linarith
  have h2 := lin_sq m (others c i)
  have h4 := lin_four m (others c i)
  rw [hS] at h2 h4
  have hS0 : 0 ≤ 1 - c i ^ 2 := by
    rw [← hS]
    exact sum_nonneg fun j _ => sq_nonneg _
  generalize c i = a at *
  have i2 := (integrable_comp_lin (others c i) (F := fun x => x ^ 2) (by fun_prop)).div_const (2 * a)
  have i4 := (integrable_comp_lin (others c i) (F := fun x => x ^ 4) (by fun_prop)).div_const
    (32 * a ^ 3)
  have j2 : Integrable (fun w => a / 2 + lin (others c i) w ^ 2 / (2 * a)) (cube m) :=
    (integrable_const _).add i2
  have h : ∫ w, (a / 2 + lin (others c i) w ^ 2 / (2 * a) - lin (others c i) w ^ 4 / (32 * a ^ 3))
      ∂cube m ≤ ∫ w, (∫ x, |a * x + lin (others c i) w| ∂unif) ∂cube m := by
    refine integral_mono_ae (j2.sub i4) ?_
      (ae_of_all _ fun w => abs_unif_ge ha _)
    have hcont : Continuous fun V : ℝ => ∫ x, |a * x + V| ∂unif := by
      simp only [integral_unif_eq]
      refine continuous_const.mul ?_
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
    exact integrable_comp_lin (others c i) hcont
  refine le_trans ?_ h
  rw [integral_sub j2 i4, integral_add (integrable_const _) i2,
    integral_const, probReal_univ, one_smul, integral_div, integral_div, h2]
  have h5 : (∫ w, lin (others c i) w ^ 4 ∂cube m) / (32 * a ^ 3)
      ≤ ((1 - a ^ 2) ^ 2 / 3) / (32 * a ^ 3) := div_le_div_of_nonneg_right h4 (by positivity)
  have ha1 : a ≤ 1 := by nlinarith
  have key : 0 ≤ 31 * a ^ 4 - 216 / 5 * a ^ 3 + 18 * a ^ 2 - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hi) (sq_nonneg (a - 7 / 10)), sq_nonneg (a ^ 2 - 7 / 10 * a),
      mul_nonneg (sub_nonneg.2 hi) (sub_nonneg.2 ha1), mul_nonneg (sub_nonneg.2 hi) (sq_nonneg a),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hi) ha.le) (sq_nonneg (a - 7 / 10))]
  have e : a / 2 + (1 - a ^ 2) / 3 / (2 * a) - (1 - a ^ 2) ^ 2 / 3 / (32 * a ^ 3) - 9 / 20
      = (31 * a ^ 4 - 216 / 5 * a ^ 3 + 18 * a ^ 2 - 1) / (96 * a ^ 3) := by
    field_simp
    ring
  have : 0 ≤ (31 * a ^ 4 - 216 / 5 * a ^ 3 + 18 * a ^ 2 - 1) / (96 * a ^ 3) := by positivity
  linarith

/-! ### Mean absolute value, no large entry -/

/-- Terms of the cosine series of the triangle wave with period `6`. -/
noncomputable def tm (n : ℕ) (x : ℝ) : ℝ :=
  1 / (n : ℝ) ^ 2 * cos (n * (π / 3) * x) - 1 / 4 * (1 / (n : ℝ) ^ 2 * cos (2 * n * (π / 3) * x))

theorem hasSum_tm (x : ℝ) : ∃ y ≤ |x|, HasSum (fun n => tm n x) (π ^ 2 / 8 - π ^ 2 * y / 12) := by
  set k := round (x / 6) with hk
  set y := |x / 6 - k| with hy
  have hy0 : 0 ≤ y := abs_nonneg _
  have hy2 : y ≤ 1 / 2 := abs_sub_round _
  have hyx : y ≤ |x| / 6 := by
    have := round_le (x / 6) 0
    rwa [Int.cast_zero, sub_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at this
  refine ⟨6 * y, by linarith, ?_⟩
  have h1 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := y) ⟨hy0, by linarith⟩
  have h2 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := 2 * y)
    ⟨by linarith, by linarith⟩
  have hB : ∀ z : ℝ, (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval z
      = z ^ 2 - z + 6⁻¹ := bernoulliFun_two
  rw [hB] at h1 h2
  have h := h1.sub (h2.mul_left (1 / 4))
  have hcos : ∀ n : ℕ, cos (2 * π * n * y) = cos (n * (π / 3) * x) := by
    intro n
    have e1 : cos (2 * π * n * y) = cos (2 * π * n * (x / 6 - k)) := by
      rw [hy, ← Real.cos_abs (2 * π * n * (x / 6 - k)), abs_mul (2 * π * n),
        abs_of_nonneg (by positivity : 0 ≤ 2 * π * (n : ℝ))]
    rw [e1, ← Real.cos_sub_int_mul_two_pi (n * (π / 3) * x) (n * k)]
    congr 1
    push_cast
    ring
  convert h using 1
  · funext n
    have h3 := hcos (2 * n)
    push_cast at h3
    rw [tm, hcos, show 2 * π * n * (2 * y) = 2 * π * (2 * n) * y by ring, h3]
  · norm_num [Nat.factorial]
    ring

theorem abs_tm_le (n : ℕ) (x : ℝ) : ‖tm n x‖ ≤ 5 / 4 * (1 / (n : ℝ) ^ 2) := by
  have h0 : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  have h1 := Real.abs_cos_le_one (n * (π / 3) * x)
  have h2 := Real.abs_cos_le_one (2 * n * (π / 3) * x)
  rw [abs_le] at h1 h2
  rw [Real.norm_eq_abs, tm, abs_le]
  constructor <;> nlinarith

theorem continuous_tm (n : ℕ) : Continuous (tm n) := by
  unfold tm
  fun_prop

theorem integral_tm (c : Fin N → ℝ) (n : ℕ) : ∫ u, tm n (lin c u) ∂cube N
    = 1 / (n : ℝ) ^ 2 * chf c (n * (π / 3)) - 1 / 4 * (1 / (n : ℝ) ^ 2 * chf c (2 * n * (π / 3))) := by
  have i : ∀ t : ℝ, Integrable (fun u => cos (t * lin c u)) (cube N) := fun t =>
    integrable_comp_lin c (F := fun x => cos (t * x)) (by fun_prop)
  simp only [tm]
  rw [integral_sub ((i _).const_mul _) (((i _).const_mul _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_cos_lin, integral_cos_lin]

theorem chf_small {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hc2 : ∀ j, c j ≤ 1 / 2)
    (hsum : ∑ j, c j ^ 2 = 1) {r : ℝ} (hr : 5 ≤ r) : |chf c (r * (π / 3))| ≤ 12 / 1000 := by
  have hπ := Real.pi_gt_d2
  set t := r * (π / 3) with ht
  have ht1 : 5.23 ≤ t := by rw [ht]; nlinarith
  have hexp1 : 85 ≤ exp (4.558) := by
    have h1 : (2.718 : ℝ) ^ 4 ≤ exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    have h2 := Real.quadratic_le_exp_of_nonneg (x := 0.558) (by norm_num)
    have h3 : exp 4.558 = exp 1 ^ 4 * exp 0.558 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      norm_num
    rw [h3]
    calc (85 : ℝ) ≤ 2.718 ^ 4 * (1 + 0.558 + 0.558 ^ 2 / 2) := by norm_num
      _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have h := DensityBound.abs_prod_sinc_le hc hc2 hsum t
  refine h.trans ?_
  have ht0 : 0 < t := by linarith
  unfold DensityBound.majorant DensityBound.tailB
  rw [abs_of_pos ht0]
  rcases le_or_gt t (2 * π) with h2 | h2
  · rw [Set.indicator_of_notMem (by simpa using h2), add_zero]
    calc exp (-(1 / 6) * t ^ 2) ≤ exp (-4.558) := Real.exp_le_exp.2 (by nlinarith)
      _ ≤ 1 / 85 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hexp1
      _ ≤ _ := by norm_num
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h2)]
    have h3 : exp (-(1 / 6) * t ^ 2) ≤ 1 / 595 := by
      have h4 : exp (-(1 / 6) * t ^ 2) ≤ exp (-(4.558 + 2)) := Real.exp_le_exp.2 (by nlinarith)
      have h5 : (7 : ℝ) ≤ exp 2 := by
        have : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [this]
        nlinarith [Real.exp_one_gt_d9]
      refine h4.trans ?_
      rw [Real.exp_neg, ← one_div, Real.exp_add]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h4 : 16 * t ^ (-4 : ℝ) ≤ 16 / 1554 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast,
        ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
      calc (1554 : ℝ) ≤ 6.28 ^ 4 := by norm_num
        _ ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    norm_num at h3 h4 ⊢
    linarith

theorem abs_small {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hc2 : ∀ j, c j ≤ 1 / 2)
    (hsum : ∑ j, c j ^ 2 = 1) : 9 / 20 ≤ ∫ u, |lin c u| ∂cube N := by
  have hπ := Real.pi_gt_d4
  have hπ' := Real.pi_lt_d4
  have hz : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := hasSum_zeta_two
  set W : ℝ → ℝ := fun x => ∑' n, tm n x with hW
  have hWc : Continuous W :=
    continuous_tsum continuous_tm (hz.summable.mul_left (5 / 4)) abs_tm_le
  have hWle : ∀ x, 3 / 2 - 12 / π ^ 2 * W x ≤ |x| := by
    intro x
    obtain ⟨y, hy, hs⟩ := hasSum_tm x
    have : W x = π ^ 2 / 8 - π ^ 2 * y / 12 := hs.tsum_eq
    rw [this]
    have e : 3 / 2 - 12 / π ^ 2 * (π ^ 2 / 8 - π ^ 2 * y / 12) = y := by
      have := Real.pi_pos
      field_simp
      ring
    linarith
  have h1 : 3 / 2 - 12 / π ^ 2 * ∫ u, W (lin c u) ∂cube N ≤ ∫ u, |lin c u| ∂cube N := by
    have h2 := integral_mono (μ := cube N)
      ((integrable_const (3 / 2)).sub ((integrable_comp_lin c hWc).const_mul (12 / π ^ 2)))
      (integrable_comp_lin c continuous_abs) fun u => hWle (lin c u)
    simp only [Pi.sub_apply] at h2
    rw [integral_sub (integrable_const _) ((integrable_comp_lin c hWc).const_mul _),
      integral_const_mul] at h2
    simpa using h2
  have hS : HasSum (fun n => ∫ u, tm n (lin c u) ∂cube N) (∫ u, W (lin c u) ∂cube N) := by
    refine hasSum_integral_of_summable_integral_norm (F := fun n u => tm n (lin c u))
      (fun n => integrable_comp_lin c (continuous_tm n)) ?_
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _) (fun n => ?_)
      (hz.summable.mul_left (5 / 4))
    have h2 := integral_mono (μ := cube N) (integrable_comp_lin c (continuous_tm n).norm)
      (integrable_const (5 / 4 * (1 / (n : ℝ) ^ 2))) fun u => abs_tm_le n (lin c u)
    simpa using h2
  set T := ∫ u, W (lin c u) ∂cube N
  have hchf : ∀ r : ℝ, 5 ≤ r → |chf c (r * (π / 3))| ≤ 12 / 1000 := fun r hr =>
    chf_small hc hc2 hsum hr
  have hc1 : chf c (1 * (π / 3)) ≤ 0.834 := by
    refine (chf_gauss hc hc2 hsum (by positivity) (by linarith)).2.trans ?_
    calc _ ≤ exp (-0.1827) := Real.exp_le_exp.2 (by nlinarith)
      _ ≤ 1 / (1 + 0.1827 + 0.1827 ^ 2 / 2) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (Real.quadratic_le_exp_of_nonneg (by norm_num))
      _ ≤ _ := by norm_num
  have hc3 : chf c (3 * (π / 3)) ≤ 0.2 := by
    refine (chf_gauss hc hc2 hsum (by positivity) (by linarith)).2.trans ?_
    have h5 : (5 : ℝ) ≤ exp 1.644 := by
      have h3 : exp 1.644 = exp 1 * exp 0.644 := by
        rw [← Real.exp_add]
        norm_num
      rw [h3]
      calc (5 : ℝ) ≤ 2.718 * (1 + 0.644 + 0.644 ^ 2 / 2) := by norm_num
        _ ≤ _ := mul_le_mul (by linarith [Real.exp_one_gt_d9])
          (Real.quadratic_le_exp_of_nonneg (by norm_num)) (by norm_num) (by positivity)
    calc _ ≤ exp (-1.644) := Real.exp_le_exp.2 (by nlinarith)
      _ ≤ 1 / 5 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) h5
      _ ≤ _ := by norm_num
  have hT : T ≤ 0.861 := by
    simp only [integral_tm] at hS
    have t1 := (hasSum_nat_add_iff' 5).2 hS
    have t2 := ((hasSum_nat_add_iff' 5).2 hz).mul_left (15 / 1000)
    have t3 := hasSum_le (fun n => ?_) t1 t2
    · have e6 := (abs_le.1 (hchf 6 (by norm_num))).1
      have e8 := (abs_le.1 (hchf 8 (by norm_num))).1
      clear_value T
      generalize hf : (fun r : ℝ => chf c (r * (π / 3))) = f at *
      have hf' : ∀ r : ℝ, chf c (r * (π / 3)) = f r := fun r => congrFun hf r
      simp only [hf'] at *
      simp only [sum_range_succ, range_zero, sum_empty] at t3
      norm_num at t3 e6 e8 hc1 hc3 ⊢
      nlinarith
    · have a1 := (abs_le.1 (hchf ((n + 5 : ℕ) : ℝ) (by push_cast; linarith [n.cast_nonneg (α := ℝ)]))).2
      have a2 := (abs_le.1 (hchf (2 * (n + 5 : ℕ) : ℝ)
        (by push_cast; linarith [n.cast_nonneg (α := ℝ)]))).1
      have h0 : 0 ≤ 1 / ((n + 5 : ℕ) : ℝ) ^ 2 := by positivity
      have b1 := mul_le_mul_of_nonneg_left a1 h0
      have b2 := mul_le_mul_of_nonneg_left a2 h0
      linarith
  have h12 : 12 / π ^ 2 ≤ 1.2171 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h0 : 0 ≤ 12 / π ^ 2 := by positivity
  nlinarith

end Analytic

open Analytic

/-! ### The results for general magnitudes -/

/-- The density is at most `0.7693` divided by the norm. -/
theorem dens_mul_norm_le {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (x : ℝ) :
    dens c x * √(∑ j, c j ^ 2) ≤ 0.7693 := by
  have hs := DensityBound.norm_pos hc
  have hsum := sum_scale hc
  set s := √(∑ j, c j ^ 2) with hsdef
  by_cases h : ∀ j, c j ≤ 13 / 20 * s
  · have hm : 1 ≤ m := by
      by_contra hm
      obtain rfl : m = 0 := by omega
      have h0 := h 0
      rw [hsdef, Fin.sum_univ_one, Real.sqrt_sq (hc 0).le] at h0
      linarith [hc 0]
    have hc' : ∀ j, 0 < c j / s := fun j => div_pos (hc j) hs
    have hρ : ∀ j, c j / s ≤ 13 / 20 := fun j => (div_le_iff₀ hs).2 (h j)
    have hint := integrable_chf hc' hρ hsum
    have hπ := Real.pi_pos
    rw [← dens_scale c hs, dens_inversion hm hc' hint]
    have h1 : ∫ t, Real.cos (t * (x / s)) * chf (fun j => c j / s) t ≤ 0.7693 * (2 * Real.pi) := by
      refine le_trans (le_trans (Real.le_norm_self _) ?_) integral_majorantA_le
      refine norm_integral_le_of_norm_le integrable_majorantA (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine le_trans ?_ (chf_le_majorant hc' hρ hsum t)
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hci := hc i
    have key : dens c x ≤ 1 / (2 * c i) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact div_le_div_of_nonneg_right measureReal_le_one (by positivity)
      · rw [dens_eq hm hc i]
        exact div_le_div_of_nonneg_right measureReal_le_one (by positivity)
    calc _ ≤ 1 / (2 * c i) * s := mul_le_mul_of_nonneg_right key hs.le
      _ ≤ _ := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith

/-- If no magnitude is more than half the norm, the density is at most `0.7` divided by the norm. -/
theorem dens_mul_norm_le_half {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j)
    (hhalf : ∀ j, c j ≤ √(∑ j, c j ^ 2) / 2) (x : ℝ) : dens c x * √(∑ j, c j ^ 2) ≤ 7 / 10 :=
  (mul_le_mul_of_nonneg_right (DensityBound.dens_le_abs hc x) (Real.sqrt_nonneg _)).trans
    (dens_zero_le hc hhalf)

/-- The second moment. -/
theorem integral_lin_sq (c : Fin N → ℝ) :
    ∫ u, lin c u ^ 2 ∂cube N = √(∑ j, c j ^ 2) ^ 2 / 3 := by
  rw [Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _), lin_sq]

/-- The fourth moment. -/
theorem integral_lin_four_le (c : Fin N → ℝ) :
    ∫ u, lin c u ^ 4 ∂cube N ≤ √(∑ j, c j ^ 2) ^ 4 / 3 := by
  rw [show √(∑ j, c j ^ 2) ^ 4 = (√(∑ j, c j ^ 2) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)]
  exact lin_four N c

/-- Upper bound for the mean absolute value. -/
theorem integral_abs_le {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) :
    ∫ u, |lin c u| ∂cube (m + 1) ≤ 0.578 * √(∑ j, c j ^ 2) := by
  have hs := DensityBound.norm_pos hc
  have h2 := integral_lin_sq c
  set s := √(∑ j, c j ^ 2)
  have i2 := integrable_comp_lin c (F := fun x => x ^ 2) (by fun_prop)
  have h := integral_mono (μ := cube (m + 1)) (integrable_comp_lin c continuous_abs)
    ((i2.div_const (2 * (0.578 * s))).add (integrable_const (0.578 * s / 2))) fun u => by
      show |lin c u| ≤ lin c u ^ 2 / (2 * (0.578 * s)) + 0.578 * s / 2
      rw [← sq_abs (lin c u), div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|lin c u| - 0.578 * s)]
  refine h.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (i2.div_const _) (integrable_const _), integral_div, h2]
  simp only [integral_const, probReal_univ, one_smul]
  have e : s ^ 2 / 3 / (2 * (0.578 * s)) = s * (1 / (3 * 2 * 0.578)) := by field_simp
  rw [e]
  norm_num
  linarith

/-- Lower bound for the mean absolute value. -/
theorem le_integral_abs {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) :
    0.45 * √(∑ j, c j ^ 2) ≤ ∫ u, |lin c u| ∂cube (m + 1) := by
  have hs := DensityBound.norm_pos hc
  have hsum := sum_scale hc
  set s := √(∑ j, c j ^ 2)
  have hc' : ∀ j, 0 < c j / s := fun j => div_pos (hc j) hs
  have key : 9 / 20 ≤ ∫ u, |lin (fun j => c j / s) u| ∂cube (m + 1) := by
    by_cases h : ∀ j, c j / s ≤ 1 / 2
    · exact abs_small hc' h hsum
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact abs_large hc' hsum hi.le
  simp only [lin_scale, abs_div, abs_of_pos hs] at key
  rw [integral_div, le_div_iff₀ hs] at key
  norm_num
  linarith

end Shepp
