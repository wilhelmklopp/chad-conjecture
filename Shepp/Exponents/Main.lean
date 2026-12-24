import Shepp.Exponents.Boxes.First
import Shepp.Exponents.Boxes.Large
import Shepp.Exponents.Boxes.Even
import Shepp.Exponents.Boxes.Second
import Shepp.Exponents.Boxes.Many

/-!
# Random exponents: the exact bound

Let `a 0, …, a (N - 1)` be positive numbers, `ε j` independent fair signs and `t j` independent and uniform
on `[0, 1]`. The mean number of zeros of `∑ ε j * a j * x ^ t j` in `(0, ∞)` is at most `1/2 + … + 1/N`
(`expectedRoots_le_harmonic`), for every number of terms `N ≥ 1` and all magnitudes.
-/

open MeasureTheory Finset

namespace Shepp

namespace Eval

variable {m : ℕ}

/-- `b 1 = 1` and the norm from `b 2` on is at least `3.59`: many small magnitudes, after rescaling. -/
theorem mainIneq_many {b : Fin (m + 3) → ℝ} (hb : Generic b) (hanti : Antitone b) (h1 : b 1 = 1)
    (hs : 3.59 ≤ nS b) (ha : b 0 ≤ 5 / 4 * nS b) : MainIneq b := by
  have hp0 := hb.1 0
  have hS := nS_pos hb.1
  have h01 : 1 ≤ b 0 := h1 ▸ hanti (Fin.zero_le _)
  have hsq : (12.88 : ℝ) ≤ nS b ^ 2 := by nlinarith
  have hall := sum_all (b := b)
  have hoth := sum_others (b := b)
  rw [h1] at hall hoth
  set T := ∑ j, b j ^ 2 with hT
  have hTp : 0 < T := by nlinarith
  have hrT : 0 < √T := Real.sqrt_pos.2 hTp
  have hT2 : √T ^ 2 = T := Real.sq_sqrt hTp.le
  have scale : ∀ r : ℝ, 0 < r → MainIneq (fun j => r * b j) → MainIneq b := fun r hr h => main_scale hr h
  rcases le_total (b 0 / √T) (re 167772) with h | h
  · -- all magnitudes are small
    have hr : 0 < (√T)⁻¹ := inv_pos.2 hrT
    refine scale _ hr (cov5 m _ (hb.scale hr) (antitone_scale hanti hr) ((√T)⁻¹ * b 1) ((√T)⁻¹ * b 0)
      ⟨?_, rfl, rfl⟩ ⟨?_, ?_, ?_⟩ ?_ ?_)
    · simp only [mul_pow]
      rw [← Finset.mul_sum, ← hT, inv_pow, hT2, inv_mul_cancel₀ hTp.ne']
    · rw [h1]; exact mul_le_mul_of_nonneg_left h01 hr.le
    · have : re 0 = 0 := by simp [re]
      rw [this]; positivity
    · rwa [inv_mul_eq_div]
    · have : re 0 = 0 := by simp [re]
      rw [this, h1]; positivity
    · rw [h1]
      exact (mul_le_mul_of_nonneg_left h01 hr.le).trans (by rwa [inv_mul_eq_div])
  · -- all but the largest are small
    set V := ∑ j, others b 0 j ^ 2 with hV
    have hVe : V = 1 + nS b ^ 2 := by linarith
    have hVp : 0 < V := by rw [hVe]; positivity
    have hrV : 0 < √V := Real.sqrt_pos.2 hVp
    have hV2 : √V ^ 2 = V := Real.sq_sqrt hVp.le
    have hVT : √V ≤ √T := Real.sqrt_le_sqrt (by nlinarith)
    have hr : 0 < (√V)⁻¹ := inv_pos.2 hrV
    have hSV : nS b ≤ √V := Real.le_sqrt_of_sq_le (by linarith)
    have hsm : (√V)⁻¹ ≤ re 293601 := by
      rw [inv_le_comm₀ hrV (re_pos (by norm_num))]
      refine le_trans ?_ hSV
      refine le_trans ?_ hs
      norm_num [re]
    refine scale _ hr (cov6 m _ (hb.scale hr) (antitone_scale hanti hr) ((√V)⁻¹ * b 1) ((√V)⁻¹ * b 0)
      ⟨?_, rfl, rfl⟩ ⟨?_, ?_, ?_⟩ ?_ ?_)
    · rw [Rows.others_scale]
      simp only [mul_pow]
      rw [← Finset.mul_sum, ← hV, inv_pow, hV2, inv_mul_cancel₀ hVp.ne']
    · rw [h1]; exact mul_le_mul_of_nonneg_left h01 hr.le
    · refine h.trans ?_
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hp0.le hrV hVT
    · rw [show re 1310720 = 5 / 4 by norm_num [re], inv_mul_eq_div, div_le_iff₀ hrV]
      linarith
    · have : re 0 = 0 := by simp [re]
      rw [this, h1]; positivity
    · rw [h1, mul_one]; exact hsm

end Eval

open Eval in
/-- The main inequality holds on the compact range. -/
theorem compactRange : CompactRange := by
  intro m b hb hanti h1 h
  have h01 : 1 ≤ b 0 := h1 ▸ hanti (Fin.zero_le _)
  have h2 : b 2 ≤ 1 := h1 ▸ hanti one_le_two'
  change 1 / 5 ≤ nS b ∧ nS b ≤ 9 / 4 ∧ b 0 ≤ 3 ∨ 9 / 4 ≤ nS b ∧ b 0 ≤ 5 / 4 * nS b at h
  rcases h with ⟨g1, g2, g3⟩ | ⟨g1, g2⟩
  · rcases le_total (nS b) (re 1782579) with k | k
    · exact cov1 m b hb hanti (nS b) (b 0) ⟨h1, rfl, rfl⟩ ⟨h01, g3⟩
        (le_trans (by norm_num [re]) g1) k
    · rcases le_total (2 * b 2) (nS b) with k2 | k2
      · exact cov3 m b hb hanti (nS b) (b 0) ⟨h1, rfl, rfl, k2⟩ ⟨h01, g3⟩ k
          (g2.trans (by norm_num [re]))
      · exact cov4 m b hb hanti (nS b) (b 0) ⟨h1, rfl, rfl, k2⟩ ⟨h01, g3⟩ k
          (le_trans (by linarith : nS b ≤ 2) (by norm_num [re]))
  · rcases le_total (nS b) (re 3774873) with k | k
    · exact cov2 m b hb hanti (nS b) (b 0) ⟨h1, rfl, rfl⟩ ⟨h01, g2⟩
        (le_trans (by norm_num [re]) g1) k
    · exact mainIneq_many hb hanti h1 (le_trans (by norm_num [re]) k) g2

/-- **The exact bound for random exponents.** For `N = m + 1` terms with arbitrary positive magnitudes `a`,
independent fair signs and independent exponents, uniform on `[0, 1]`, the mean number of zeros of
`∑ ε j * a j * x ^ t j` in `(0, ∞)` is at most `1/2 + 1/3 + … + 1/N`. -/
theorem expectedRoots_le_harmonic {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : ∀ j, 0 < a j) :
    expectedRoots a ≤ ENNReal.ofReal (∑ s ∈ range m, 1 / ((s : ℝ) + 2)) :=
  expectedRoots_le compactRange a ha

end Shepp
