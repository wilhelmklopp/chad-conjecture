import Shepp.Ceiling.DensityBound

/-!
# The density is at most `0.77 / norm`

The bound of `DensityBound` for entries up to `0.65` of the norm; a larger entry bounds the density directly.
-/

open MeasureTheory Finset
namespace Shepp

variable {m N : ℕ}

namespace DensitySharp

open Real Filter Topology FourierTransform DensityBound

/-- The part of the bound for large argument. -/
noncomputable def tailB (r : ℝ) : ℝ :=
  (Set.Ioi (π / (13 / 20))).indicator (fun r => (13 / 20) ^ (-(59 / 25) : ℝ) * r ^ (-(59 / 25) : ℝ)) r

theorem tailB_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ tailB r :=
  Set.indicator_apply_nonneg fun _ => by positivity

/-- The bound for the product of `sinc`s. -/
noncomputable def majorant (t : ℝ) : ℝ := exp (-(1 / 6) * t ^ 2) + tailB |t|

theorem abs_prod_sinc_le {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hc2 : ∀ j, c j ≤ 13 / 20)
    (hsum : ∑ j, c j ^ 2 = 1) (t : ℝ) : |∏ j, sinc (t * c j)| ≤ majorant t := by
  have habs : |∏ j, sinc (t * c j)| = ∏ j, |sinc (|t| * c j)| := by
    rw [abs_prod]
    refine prod_congr rfl fun j _ => ?_
    rcases abs_choice t with h | h
    · rw [h]
    · rw [h, neg_mul, sinc_neg]
  rw [habs, majorant]
  have ht := abs_nonneg t
  rcases le_or_gt |t| (π / (13 / 20)) with h | h
  · have hb : ∀ j, |sinc (|t| * c j)| ≤ exp (-((|t| * c j) ^ 2 / 6)) := by
      intro j
      have h1 : |(|t| * c j)| ≤ π := by
        rw [abs_of_nonneg (mul_nonneg ht (hc j).le)]
        rw [le_div_iff₀ (by norm_num)] at h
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
  · have hπ := Real.pi_gt_three
    have hR : π < 13 / 20 * |t| := by rw [div_lt_iff₀ (by norm_num)] at h; linarith
    have ht0 : 0 < |t| := by linarith
    have hb : ∀ j, |sinc (|t| * c j)| ≤ exp (-((c j / (13 / 20)) ^ 2 * log (13 / 20 * |t|))) := by
      intro j
      have := abs_sinc_tail (R := 13 / 20 * |t|) (q := c j / (13 / 20)) hR.le
        (by have := hc j; positivity) (by rw [div_le_one (by norm_num)]; exact hc2 j)
      rwa [show 13 / 20 * |t| * (c j / (13 / 20)) = |t| * c j by ring] at this
    have hlog : 0 ≤ log (13 / 20 * |t|) := Real.log_nonneg (by linarith)
    calc _ ≤ ∏ j, exp (-((c j / (13 / 20)) ^ 2 * log (13 / 20 * |t|))) :=
          Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hb j
      _ = exp (log (13 / 20 * |t|) * (-(400 / 169))) := by
          rw [← Real.exp_sum]
          congr 1
          calc _ = ∑ j, (-(400 / 169) * log (13 / 20 * |t|)) * c j ^ 2 :=
                sum_congr rfl fun j _ => by ring
              _ = _ := by rw [← mul_sum, hsum]; ring
      _ ≤ exp (log (13 / 20 * |t|) * (-(59 / 25))) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith
      _ = tailB |t| := by
          rw [tailB, Set.indicator_of_mem (Set.mem_Ioi.2 h), ← Real.rpow_def_of_pos (by positivity),
            Real.mul_rpow (by norm_num) ht]
      _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos _).le

theorem integral_tailB' : ∫ t : ℝ, tailB |t| = 500 / 221 * π ^ (-(34 / 25) : ℝ) := by
  have hπ := Real.pi_pos
  rw [integral_comp_abs (f := tailB)]
  have h1 : ∫ x in Set.Ioi (0 : ℝ), tailB x
      = ∫ x in Set.Ioi (π / (13 / 20)), (13 / 20) ^ (-(59 / 25) : ℝ) * x ^ (-(59 / 25) : ℝ) := by
    simp only [tailB]
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_of_le_right (by positivity)]
  rw [h1, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by positivity)]
  rw [show (-(59 / 25) + 1 : ℝ) = -(34 / 25) by norm_num, Real.div_rpow hπ.le (by norm_num)]
  have e : (13 / 20 : ℝ) ^ (-(59 / 25) : ℝ) = (13 / 20 : ℝ) ^ (-(34 / 25) : ℝ) * (20 / 13) := by
    rw [show (-(59 / 25) : ℝ) = -(34 / 25) + -1 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_neg_one]
    norm_num
  rw [e]
  have h0 : (13 / 20 : ℝ) ^ (-(34 / 25) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp
  norm_num

theorem integrable_tailB : Integrable fun t : ℝ => tailB |t| := by
  by_contra h
  have h1 := integral_undef h
  rw [integral_tailB'] at h1
  have := Real.pi_pos
  exact absurd h1 (by positivity)

theorem integrable_majorant : Integrable majorant :=
  (integrable_exp_neg_mul_sq (by norm_num)).add integrable_tailB

theorem integral_majorant_le : ∫ t, majorant t ≤ 77 / 100 * (2 * π) := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  unfold majorant
  rw [integral_add (integrable_exp_neg_mul_sq (by norm_num)) integrable_tailB, integral_gaussian,
    integral_tailB']
  have h3 : √(π / (1 / 6)) ≤ 4.348 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h4 : π ^ (-(34 / 25) : ℝ) ≤ 0.2112 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (25 : ℕ) ≠ 0)).1 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (-(34 / 25) * ((25 : ℕ) : ℝ) : ℝ) = -((34 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
    have : (3.14 : ℝ) ^ 34 ≤ π ^ 34 := pow_le_pow_left₀ (by norm_num) h1.le 34
    refine (inv_anti₀ (by positivity) this).trans ?_
    norm_num
  linarith

end DensitySharp

open DensityBound FourierTransform in
/-- If no entry is more than `0.65` of the norm, the density at `0` is at most `0.77 / norm`. -/
theorem dens_zero_le_77 {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j)
    (hhalf : ∀ j, b j ≤ 13 / 20 * √(∑ l, b l ^ 2)) : dens b 0 * √(∑ l, b l ^ 2) ≤ 77 / 100 := by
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
  have hbound : ∀ w : ℝ, ‖𝓕 (fun x => (dens b x : ℂ)) w‖ ≤ DensitySharp.majorant (2 * Real.pi * s * w) := by
    intro w
    rw [fourier_dens hm hb, Complex.norm_real, Real.norm_eq_abs]
    have := DensitySharp.abs_prod_sinc_le (c := fun j => b j / s) (fun j => div_pos (hb j) hs)
      (fun j => by rw [div_le_iff₀ hs]; linarith [hhalf j])
      (by simp only [div_pow]; rw [← sum_div, ← hs2, div_self (by positivity)])
      (2 * Real.pi * s * w)
    refine le_of_eq_of_le ?_ this
    congr 1
    refine prod_congr rfl fun j _ => ?_
    congr 1
    field_simp
  have hmaj : Integrable fun w : ℝ => DensitySharp.majorant (2 * Real.pi * s * w) :=
    DensitySharp.integrable_majorant.comp_mul_left' hK.ne'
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
  have h1 : dens b 0 ≤ ∫ w : ℝ, DensitySharp.majorant (2 * Real.pi * s * w) := by
    calc dens b 0 = ‖((dens b 0 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (dens_nonneg hb 0)]
      _ = ‖∫ w : ℝ, 𝓕 (fun x => (dens b x : ℂ)) w‖ := by
          rw [← hinv, Real.fourierInv_eq']
          simp
      _ ≤ _ := norm_integral_le_of_norm_le hmaj (ae_of_all _ hbound)
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hK), smul_eq_mul] at h1
  have h2 : dens b 0 ≤ (2 * Real.pi * s)⁻¹ * (77 / 100 * (2 * Real.pi)) :=
    h1.trans (mul_le_mul_of_nonneg_left DensitySharp.integral_majorant_le (inv_pos.2 hK).le)
  calc dens b 0 * s ≤ (2 * Real.pi * s)⁻¹ * (77 / 100 * (2 * Real.pi)) * s :=
        mul_le_mul_of_nonneg_right h2 hs.le
    _ = 77 / 100 := by field_simp

open DensityBound in
/-- The density times the norm is at most `0.77`. -/
theorem dens_le_77 {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (x : ℝ) :
    dens b x * √(∑ l, b l ^ 2) ≤ 77 / 100 := by
  have hs := norm_pos hb
  by_cases hhalf : ∀ j, b j ≤ 13 / 20 * √(∑ l, b l ^ 2)
  · exact (mul_le_mul_of_nonneg_right (dens_le_abs hb x) hs.le).trans (dens_zero_le_77 hb hhalf)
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
    _ ≤ 77 / 100 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith

end Shepp
