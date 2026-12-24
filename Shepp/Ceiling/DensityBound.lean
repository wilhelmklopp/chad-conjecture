import Shepp.Ceiling.Basic
import Shepp.Ceiling.Density

/-! # Upper bounds for the density

`dens b` is continuous with an integrable Fourier transform, a product of `sinc`s, so Fourier inversion
bounds `dens b 0` by the integral of the absolute value of that product. For `|x| ≤ π` we use
`0 ≤ sinc x ≤ exp (-x ^ 2 / 6)` (Euler's product), further out `|sinc x| ≤ 1 / |x|`. -/

open MeasureTheory Finset
namespace Shepp

variable {m N : ℕ}

namespace DensityBound

open Real Filter Topology FourierTransform

/-- From Euler's product for the sine. -/
theorem sinc_bounds {x : ℝ} (hx : |x| ≤ π) : 0 ≤ sinc x ∧ sinc x ≤ exp (-(x ^ 2 / 6)) := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  have hπ := Real.pi_pos
  set y := x / π with hy
  have hxy : π * y = x := by rw [hy]; field_simp
  have hy1 : y ^ 2 ≤ 1 := by
    rw [hy, div_pow, div_le_one (by positivity), ← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hlim : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n, ((1 : ℝ) - y ^ 2 / ((j : ℝ) + 1) ^ 2))
      atTop (𝓝 (sinc x)) := by
    have h := (Real.tendsto_euler_sin_prod y).div_const x
    rw [hxy, ← sinc_of_ne_zero h0] at h
    refine h.congr fun n => ?_
    field_simp
  have hfac : ∀ j : ℕ, 0 ≤ (1 : ℝ) - y ^ 2 / ((j : ℝ) + 1) ^ 2 := by
    intro j
    have hj : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  refine ⟨ge_of_tendsto' hlim fun n => prod_nonneg fun j _ => hfac j, ?_⟩
  have hsum : HasSum (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using h
  have hlim2 : Tendsto (fun n : ℕ => exp (-(y ^ 2 * ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2)))
      atTop (𝓝 (exp (-(x ^ 2 / 6)))) := by
    have h := (Real.continuous_exp.tendsto _).comp ((hsum.tendsto_sum_nat.const_mul (y ^ 2)).neg)
    have e : -(y ^ 2 * (π ^ 2 / 6)) = -(x ^ 2 / 6) := by rw [← hxy]; ring
    rw [e] at h
    exact h
  refine le_of_tendsto_of_tendsto' hlim hlim2 fun n => ?_
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => hfac j) fun j _ => ?_
  have := Real.add_one_le_exp (-(y ^ 2 * (1 / ((j : ℝ) + 1) ^ 2)))
  calc (1 : ℝ) - y ^ 2 / ((j : ℝ) + 1) ^ 2 = -(y ^ 2 * (1 / ((j : ℝ) + 1) ^ 2)) + 1 := by ring
    _ ≤ _ := this

theorem abs_sinc_tail {R q : ℝ} (hR : π ≤ R) (hq0 : 0 < q) (hq : q ≤ 1) :
    |sinc (R * q)| ≤ exp (-(q ^ 2 * log R)) := by
  have hπ := Real.pi_gt_three
  have hR0 : 0 < R := by linarith
  have hx0 : 0 < R * q := by positivity
  rcases le_or_gt (R * q) π with h | h
  · have hb := sinc_bounds (x := R * q) (by rwa [abs_of_pos hx0])
    rw [abs_of_nonneg hb.1]
    refine hb.2.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    have hlog : log R ≤ R ^ 2 / 6 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < R / 2 by positivity)
      rw [Real.log_div hR0.ne' two_ne_zero] at h1
      have h2 := Real.log_two_lt_d9
      nlinarith
    calc q ^ 2 * log R ≤ q ^ 2 * (R ^ 2 / 6) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (R * q) ^ 2 / 6 := by ring
  · have h1 : |sinc (R * q)| ≤ exp (-log (R * q)) := by
      rw [Real.exp_neg, Real.exp_log hx0, sinc_of_ne_zero hx0.ne', abs_div, abs_of_pos hx0,
        div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
    refine h1.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    have he : exp ((2 : ℝ)⁻¹) ≤ 3 := by
      have := Real.exp_one_lt_d9
      have h2 : exp ((2 : ℝ)⁻¹) ≤ exp 1 := Real.exp_le_exp.2 (by norm_num)
      linarith
    have hxR : R * q ≤ R := mul_le_of_le_one_right hR0.le hq
    have hanti := Real.log_div_self_rpow_antitoneOn (a := 2) two_pos
      (show R * q ∈ Set.Ici (exp ((2 : ℝ)⁻¹)) from Set.mem_Ici.2 (by linarith))
      (show R ∈ Set.Ici (exp ((2 : ℝ)⁻¹)) from Set.mem_Ici.2 (by linarith)) hxR
    simp only [Real.rpow_two] at hanti
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hanti
    have h3 : (q ^ 2 * log R) * R ^ 2 ≤ log (R * q) * R ^ 2 := by
      calc _ = log R * (R * q) ^ 2 := by ring
        _ ≤ _ := hanti
    exact le_of_mul_le_mul_right h3 (by positivity)

/-- The part of the bound for large argument. -/
noncomputable def tailB (r : ℝ) : ℝ := (Set.Ioi (2 * π)).indicator (fun r => 16 * r ^ (-4 : ℝ)) r

theorem tailB_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ tailB r :=
  Set.indicator_apply_nonneg fun _ => by positivity

/-- The bound for the product of `sinc`s. -/
noncomputable def majorant (t : ℝ) : ℝ := exp (-(1 / 6) * t ^ 2) + tailB |t|

theorem abs_prod_sinc_le {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hc2 : ∀ j, c j ≤ 1 / 2)
    (hsum : ∑ j, c j ^ 2 = 1) (t : ℝ) : |∏ j, sinc (t * c j)| ≤ majorant t := by
  have habs : |∏ j, sinc (t * c j)| = ∏ j, |sinc (|t| * c j)| := by
    rw [abs_prod]
    refine prod_congr rfl fun j _ => ?_
    rcases abs_choice t with h | h
    · rw [h]
    · rw [h, neg_mul, sinc_neg]
  rw [habs, majorant]
  have ht := abs_nonneg t
  rcases le_or_gt |t| (2 * π) with h | h
  · have hb : ∀ j, |sinc (|t| * c j)| ≤ exp (-((|t| * c j) ^ 2 / 6)) := by
      intro j
      have h1 : |(|t| * c j)| ≤ π := by
        rw [abs_of_nonneg (mul_nonneg ht (hc j).le)]
        nlinarith [hc j, hc2 j]
      have h2 := sinc_bounds h1
      rw [abs_of_nonneg h2.1]
      exact h2.2
    calc _ ≤ ∏ j, exp (-((|t| * c j) ^ 2 / 6)) :=
          Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hb j
      _ = exp (-(1 / 6) * t ^ 2) := by
          rw [← Real.exp_sum]
          congr 1
          calc ∑ j, -((|t| * c j) ^ 2 / 6) = ∑ j, (-(1 / 6) * |t| ^ 2) * c j ^ 2 :=
                sum_congr rfl fun j _ => by ring
            _ = _ := by rw [← mul_sum, hsum, mul_one, sq_abs]
      _ ≤ _ := le_add_of_nonneg_right (tailB_nonneg ht)
  · have hπ := Real.pi_pos
    have ht0 : 0 < |t| := by linarith
    have hb : ∀ j, |sinc (|t| * c j)| ≤ exp (-((2 * c j) ^ 2 * log (|t| / 2))) := by
      intro j
      have := abs_sinc_tail (R := |t| / 2) (q := 2 * c j) (by linarith) (by linarith [hc j])
        (by linarith [hc2 j])
      rwa [show |t| / 2 * (2 * c j) = |t| * c j by ring] at this
    calc _ ≤ ∏ j, exp (-((2 * c j) ^ 2 * log (|t| / 2))) :=
          Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hb j
      _ = tailB |t| := by
          rw [← Real.exp_sum, tailB, Set.indicator_of_mem (Set.mem_Ioi.2 h)]
          have e : ∑ j, -((2 * c j) ^ 2 * log (|t| / 2)) = log (|t| / 2) * (-4) := by
            calc _ = ∑ j, (-4 * log (|t| / 2)) * c j ^ 2 := sum_congr rfl fun j _ => by ring
              _ = _ := by rw [← mul_sum, hsum]; ring
          rw [e, ← Real.rpow_def_of_pos (by positivity), Real.div_rpow ht (by norm_num)]
          have : (2 : ℝ) ^ (-4 : ℝ) = 16⁻¹ := by
            rw [Real.rpow_neg (by norm_num)]; norm_num
          rw [this, div_inv_eq_mul, mul_comm]
      _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos _).le

theorem integral_tailB : ∫ t : ℝ, tailB |t| = 4 / (3 * π ^ 3) := by
  have hπ := Real.pi_pos
  rw [integral_comp_abs (f := tailB)]
  have h1 : ∫ x in Set.Ioi (0 : ℝ), tailB x = ∫ x in Set.Ioi (2 * π), 16 * x ^ (-4 : ℝ) := by
    simp only [tailB]
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_of_le_right (by positivity)]
  rw [h1, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by positivity)]
  have h2 : (2 * π) ^ (-4 + 1 : ℝ) = ((2 * π) ^ 3)⁻¹ := by
    rw [show (-4 + 1 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  rw [h2]
  field_simp
  norm_num

theorem integrable_tailB : Integrable fun t : ℝ => tailB |t| := by
  by_contra h
  have h1 := integral_undef h
  rw [integral_tailB] at h1
  have := Real.pi_pos
  exact absurd h1 (by positivity)

theorem integrable_majorant : Integrable majorant :=
  (integrable_exp_neg_mul_sq (by norm_num)).add integrable_tailB

theorem integral_majorant_le : ∫ t, majorant t ≤ 7 / 10 * (2 * π) := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  unfold majorant
  rw [integral_add (integrable_exp_neg_mul_sq (by norm_num)) integrable_tailB, integral_gaussian,
    integral_tailB]
  have h3 : √(π / (1 / 6)) ≤ 4.348 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h4 : 4 / (3 * π ^ 3) ≤ 0.0432 := by
    have : (3.14 : ℝ) ^ 3 ≤ π ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem integral_cexp_unif (a : ℝ) :
    ∫ u, Complex.exp (((a * u : ℝ) : ℂ) * Complex.I) ∂unif = (sinc a : ℂ) := by
  rw [unif, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
    norm_num
  have h := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1)
    (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) ha
  rw [h, mul_neg, mul_one, integral_exp_mul_I_eq_sinc]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.real_smul, Complex.ofReal_inv]
  push_cast
  field_simp

theorem integral_cexp_lin (b : Fin N → ℝ) (t : ℝ) :
    ∫ u, Complex.exp (((t * lin b u : ℝ) : ℂ) * Complex.I) ∂(cube N)
      = ((∏ j, sinc (t * b j) : ℝ) : ℂ) := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ : Fin N => unif)
    fun (j : Fin N) (x : ℝ) => Complex.exp (((t * b j * x : ℝ) : ℂ) * Complex.I)
  simp only [integral_cexp_unif] at h
  rw [Complex.ofReal_prod, ← h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, lin, mul_sum]
  congr 3
  exact sum_congr rfl fun j _ => by ring

theorem measurable_lin (b : Fin N → ℝ) : Measurable (lin b) := by
  unfold lin
  fun_prop

/-- The law of `∑ b j * u j` has density `dens b`. -/
theorem map_lin {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) :
    (cube (m + 1)).map (lin b) = volume.withDensity fun x => ENNReal.ofReal (dens b x) := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_lin b) hA, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_dens hb).integrableOn
      (ae_of_all _ fun x => dens_nonneg hb x), ← prob_eq_integral_dens hb hA]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

theorem integral_mul_dens (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) {g : ℝ → ℂ}
    (hg : Continuous g) : ∫ u, g (lin b u) ∂(cube (m + 1)) = ∫ x, g x * (dens b x : ℂ) := by
  rw [← integral_map (measurable_lin b).aemeasurable hg.aestronglyMeasurable, map_lin hb,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_dens hm hb).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (dens_nonneg hb x), Complex.real_smul, mul_comm]

theorem fourier_dens (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (w : ℝ) :
    𝓕 (fun x => (dens b x : ℂ)) w = ((∏ j, sinc (2 * π * w * b j) : ℝ) : ℂ) := by
  have h1 : ∏ j, sinc (2 * π * w * b j) = ∏ j, sinc (-(2 * π * w) * b j) :=
    prod_congr rfl fun j _ => by rw [neg_mul, sinc_neg]
  rw [Real.fourier_real_eq_integral_exp_smul, h1, ← integral_cexp_lin,
    integral_mul_dens hm hb (g := fun x : ℝ => Complex.exp (((-(2 * π * w) * x : ℝ) : ℂ) * Complex.I))
      (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  congr 4
  ring

theorem dens_le_abs {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (x : ℝ) : dens b x ≤ dens b 0 := by
  have h : dens b x = dens b |x| := by
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h, dens_neg hb]
  rw [h]
  exact dens_antitone hb (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (abs_nonneg x)) (abs_nonneg x)

theorem norm_pos {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) : 0 < √(∑ l, b l ^ 2) :=
  Real.sqrt_pos.2 (sum_pos (fun j _ => pow_pos (hb j) 2) univ_nonempty)

end DensityBound

open DensityBound FourierTransform in
/-- If no entry is more than half the norm, the density at `0` is at most `0.7 / norm`. -/
theorem dens_zero_le {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j)
    (hhalf : ∀ j, b j ≤ √(∑ l, b l ^ 2) / 2) : dens b 0 * √(∑ l, b l ^ 2) ≤ 7 / 10 := by
  have hs := norm_pos hb
  have hs2 : √(∑ l, b l ^ 2) ^ 2 = ∑ l, b l ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg (b j))
  have hm : 1 ≤ m := by
    by_contra h
    obtain rfl : m = 0 := by omega
    have h0 := hhalf 0
    rw [Fin.sum_univ_one, Real.sqrt_sq (hb 0).le] at h0
    linarith [hb 0]
  set s := √(∑ l, b l ^ 2) with hsdef
  have hπ := Real.pi_pos
  have hK : 0 < 2 * Real.pi * s := by positivity
  have hbound : ∀ w : ℝ, ‖𝓕 (fun x => (dens b x : ℂ)) w‖ ≤ majorant (2 * Real.pi * s * w) := by
    intro w
    rw [fourier_dens hm hb, Complex.norm_real, Real.norm_eq_abs]
    have := abs_prod_sinc_le (c := fun j => b j / s) (fun j => div_pos (hb j) hs)
      (fun j => by rw [div_le_iff₀ hs]; linarith [hhalf j])
      (by simp only [div_pow]; rw [← sum_div, ← hs2, div_self (by positivity)])
      (2 * Real.pi * s * w)
    refine le_of_eq_of_le ?_ this
    congr 1
    refine prod_congr rfl fun j _ => ?_
    congr 1
    field_simp
  have hmaj : Integrable fun w : ℝ => majorant (2 * Real.pi * s * w) :=
    integrable_majorant.comp_mul_left' hK.ne'
  have hF : Integrable (𝓕 fun x => (dens b x : ℂ)) := by
    refine hmaj.mono' ?_ (ae_of_all _ hbound)
    rw [show (𝓕 fun x => (dens b x : ℂ))
      = fun w => ((∏ j, Real.sinc (2 * Real.pi * w * b j) : ℝ) : ℂ) from
      funext fun w => fourier_dens hm hb w]
    refine Continuous.aestronglyMeasurable (Complex.continuous_ofReal.comp ?_)
    exact continuous_finsetProd _ fun j _ => Real.continuous_sinc.comp (by fun_prop)
  have hinv : 𝓕⁻ (𝓕 fun x => (dens b x : ℂ)) 0 = ((dens b 0 : ℝ) : ℂ) :=
    (integrable_dens hb).ofReal (𝕜 := ℂ) |>.fourierInv_fourier_eq hF (v := 0)
    (Complex.continuous_ofReal.comp (continuous_dens hm hb)).continuousAt
  have h1 : dens b 0 ≤ ∫ w : ℝ, majorant (2 * Real.pi * s * w) := by
    calc dens b 0 = ‖((dens b 0 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (dens_nonneg hb 0)]
      _ = ‖∫ w : ℝ, 𝓕 (fun x => (dens b x : ℂ)) w‖ := by
          rw [← hinv, Real.fourierInv_eq']
          simp
      _ ≤ _ := norm_integral_le_of_norm_le hmaj (ae_of_all _ hbound)
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hK), smul_eq_mul] at h1
  have h2 : dens b 0 ≤ (2 * Real.pi * s)⁻¹ * (7 / 10 * (2 * Real.pi)) :=
    h1.trans (mul_le_mul_of_nonneg_left integral_majorant_le (inv_pos.2 hK).le)
  calc dens b 0 * s ≤ (2 * Real.pi * s)⁻¹ * (7 / 10 * (2 * Real.pi)) * s :=
        mul_le_mul_of_nonneg_right h2 hs.le
    _ = 7 / 10 := by field_simp

open DensityBound in
theorem dens_le {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (x : ℝ) :
    dens b x * √(∑ l, b l ^ 2) ≤ 1 := by
  have hs := norm_pos hb
  by_cases hhalf : ∀ j, b j ≤ √(∑ l, b l ^ 2) / 2
  · have h1 := mul_le_mul_of_nonneg_right (dens_le_abs hb x) hs.le
    linarith [dens_zero_le hb hhalf]
  push Not at hhalf
  obtain ⟨i, hi⟩ := hhalf
  have hbi := hb i
  have key : dens b x ≤ 1 / (2 * b i) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact div_le_div_of_nonneg_right measureReal_le_one (by positivity)
    · rw [dens_eq hm hb i]
      exact div_le_div_of_nonneg_right measureReal_le_one (by positivity)
  calc _ ≤ 1 / (2 * b i) * √(∑ l, b l ^ 2) := mul_le_mul_of_nonneg_right key hs.le
    _ ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      linarith

end Shepp
