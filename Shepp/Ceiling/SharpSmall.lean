import Shepp.Ceiling.SharpWeighted
import Shepp.Ceiling.SharpLarge

/-!
# Only small magnitudes, with free parameters

All magnitudes are at most `r`. The input is a swap bound with free constants `T`, `δ`, `R`, `η`.
-/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

namespace Comparison

open SmallEntries

/-- A swap bound with free constants. -/
def SwapBound (m : ℕ) (A η T δ R : ℝ) : Prop :=
  ∀ x : Fin m → ℝ, ∑ j, x j = 0 → ∑ j, x j ^ 2 = 1 → (∀ j, |x j| ≤ A) → ∀ ℓ : ℝ, 0 ≤ ℓ →
    (1 - η) * avgPerm (fun σ => if |lin x (wt σ)| < ℓ then (1 : ℝ) else 0)
      ≤ (3 * (1 + 1 / m) * avgPerm (fun σ => |lin x (wt σ)|) + T) * (ℓ + δ) + R

theorem swapBound_plain (hm : 64 ≤ m) {A η : ℝ} (hη : 0 < η) :
    SwapBound m A η 0 (2 * A / (m + 1)) ((11 / 50 * A ^ 2 + 29 / 5 / m) / (4 * η)) := by
  intro x h0 h2 hA ℓ hℓ
  have h := Swap.main_sharp (x := x) hm h0 h2 hA hℓ hη (fun y => if |y| < ℓ then 1 else 0)
    (fun y hy => by simp [hy]) (fun y hy => by simp [hy])
  rw [add_zero]
  exact h

theorem swapBound_weighted (hm : 64 ≤ m) {A η s : ℝ} (hA0 : 0 < A) (hA1 : A ^ 2 ≤ 1 / 2) (hη : 0 < η)
    (hη1 : η ≤ 1) (hs0 : 0 ≤ s) (hs : 1 + 16 / 5 * A ^ 2 ≤ s ^ 2) :
    SwapBound m A η (Swap.lossT m A s) (4 * A / (m + 1))
      (5 / (4 * m * η) + Real.exp (-(2 / (9 * A ^ 2)))) := by
  intro x h0 h2 hA ℓ hℓ
  exact Swap.weighted_main (x := x) h2 h0 hA0 hA hA1 hm hs0 hs hℓ hη hη1
    (fun y => if |y| < ℓ then 1 else 0) (fun y hy => by simp [hy]) (fun y hy => by simp [hy])

/-- The comparison when all magnitudes are at most `r`. -/
theorem small_gen (hm : 64 ≤ n + 1 + 1) {b : Fin (n + 1 + 1 + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) {r d s A η T δ R G Z : ℝ} (hr0 : 0 < r) (hr : ∀ i, b i ≤ r)
    (hd0 : 0 < d) (hd : d ^ 2 ≤ 1 - (1 + 1 / ((n : ℝ) + 2)) * r ^ 2)
    (hs0 : 0 < s) (hs : s ^ 2 ≤ 1 - 2 * r ^ 2) (hrs : r ≤ 45 / 100 * s)
    (hA : (1 + 1 / ((n : ℝ) + 2)) * r ≤ A * d) (hη : 0 < η) (hη1 : η < 1) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hR : 0 ≤ R) (hsw : SwapBound (n + 1 + 1) A η T δ R)
    (hG : 2 * (1 + r ^ 2 / (((n : ℝ) + 2) * d ^ 2))
        * ((gauss 0 + 14 / 100 * (r / s) ^ 2) / s) + √(3 / ((n : ℝ) + 3)) / d ^ 2 ≤ G)
    (hZ : ((1 + 1 / ((n : ℝ) + 2)) * G + T / d) / (1 - η)
        - 2 * (gauss 0 - 14 / 100 * r ^ 2) ≤ Z) (hZ0 : 0 ≤ Z) :
    ∑ i, part b i ≤ Z + (((1 + 1 / ((n : ℝ) + 2)) * G + T) * δ + R) / (1 - η)
      * (81 / 100 * √((n : ℝ) + 2)) := by
  classical
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have eN : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (n : ℝ) + 2 := ⟨_, rfl⟩
  have hM3 : (n : ℝ) + 3 = M + 1 := by rw [hM]; ring
  rw [← hM] at hd hA hG hZ hN eN ⊢
  rw [hM3] at hG
  set c := 1 + 1 / M with hc
  have hc1 : 1 ≤ c := by rw [hc]; have : 0 ≤ 1 / M := by positivity
                         linarith
  have h1η : 0 < 1 - η := by linarith
  have hg := Sharp.gauss_zero_bounds
  have hg00 : 0 ≤ gauss 0 := by linarith [hg.1]
  have hG0 : 0 ≤ G := by
    refine le_trans ?_ hG
    positivity
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg r]
  have hrr : r ≤ 45 / 100 := by linarith
  set P0 := ((c * G + T) * δ + R) / (1 - η) with hP0
  have hP00 : 0 ≤ P0 := by positivity
  have hpart : ∀ i, part b i ≤ (b i * Z + P0) * infl b i := by
    intro i
    refine part_le b i _ fun e he => ?_
    obtain ⟨hvne, hvabs, hsq⟩ := signed_facts hb hnorm i e
    set v : Fin (n + 1 + 1) → ℝ := fun j => others b i j * sg (e j) with hv
    have hbi := hb.1 i
    have hbr := hr i
    have hT1 : |∑ j, v j| < b i := he
    set h := |∑ j, v j| with hh
    have h0 : 0 ≤ h := abs_nonneg _
    have hTsq : (∑ j, v j) ^ 2 = h ^ 2 := (sq_abs _).symm
    have hh2 : h ^ 2 ≤ b i ^ 2 := pow_le_pow_left₀ h0 hT1.le 2
    have hbi2 : b i ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hbi.le hbr 2
    set S := 1 - b i ^ 2 with hS
    have hMinv : 0 ≤ 1 / M := by positivity
    -- the scale
    have hdS : d ^ 2 ≤ S - (∑ j, v j) ^ 2 / M := by
      rw [hTsq]
      have : h ^ 2 / M ≤ r ^ 2 / M := by gcongr; linarith
      have e1 : (1 + 1 / M) * r ^ 2 = r ^ 2 + r ^ 2 / M := by ring
      rw [hc, e1] at hd
      linarith
    set D := √(S - (∑ j, v j) ^ 2 / M) with hD
    have hD2 : D ^ 2 = S - (∑ j, v j) ^ 2 / M := Real.sq_sqrt (by linarith [sq_nonneg d])
    have hdD : d ≤ D := Real.le_sqrt_of_sq_le hdS
    have hDp : 0 < D := by linarith
    have hD1 : D ≤ 1 := by
      refine Real.sqrt_le_one.2 ?_
      have : 0 ≤ (∑ j, v j) ^ 2 / M := by positivity
      linarith [sq_nonneg (b i)]
    obtain ⟨x, hx, hx0, hx1, hxl⟩ := exists_center (m := n + 1 + 1) (by omega) v hDp (by
      rw [hsq, eN]; exact hD2)
    rw [eN] at hx
    have hxA : ∀ j, |x j| ≤ A := by
      intro j
      rw [hx, abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
      have h1 : |v j - (∑ l, v l) / M| ≤ |v j| + |(∑ l, v l) / M| := abs_sub _ _
      have h2 : |(∑ l, v l) / M| ≤ r / M := by
        rw [abs_div, abs_of_pos hN, ← hh]; gcongr; linarith
      have h3 : |v j| ≤ r := by rw [hvabs]; exact hr _
      have hA0 : 0 ≤ A := by
        by_contra hneg
        have : A * d < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hd0
        have : 0 ≤ c * r := by positivity
        linarith
      have h4 : A * d ≤ A * D := by gcongr
      have e1 : c * r = r + r / M := by rw [hc]; ring
      linarith
    -- the mean absolute value
    set F := avgPerm fun σ => |lin x (wt σ)| with hF
    have hdF : D * F = avgPerm fun σ => |lin v (wt σ)| := by
      rw [hF, mul_avgPerm]
      congr 1
      funext σ
      rw [hxl, abs_mul, abs_of_pos hDp]
    have hF1 : 3 * F ≤ G * D := by
      have h1 := avg_abs_le_sharp (m := n + 1 + 1) (by omega) v
      rw [← hdF, hsq, eN, integral_abs_lin] at h1
      have h2 := Sharp.abs_moment_le (b := fun j => |v j|) (fun j => abs_pos.2 (hvne j)) (S := S)
        (r := r) (s := s) (by simp only [sq_abs]; exact hsq) (fun j => by rw [hvabs]; exact hr _)
        hs0 (by linarith) hrs
      have h3 : 3 * √((S + (∑ j, v j) ^ 2) / (3 * (M + 1))) ≤ √(3 / (M + 1)) := by
        have e9 : √(9 : ℝ) = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        have e2 : 9 * ((S + (∑ j, v j) ^ 2) / (3 * (M + 1))) = 3 * (S + (∑ j, v j) ^ 2) / (M + 1) := by
          rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring
        rw [← e9, ← Real.sqrt_mul (by norm_num), e9, e2]
        refine Real.sqrt_le_sqrt ?_
        gcongr
        linarith
      -- `S ≤ (1 + r² / (M d²)) D²`
      have h4 : S ≤ (1 + r ^ 2 / (M * d ^ 2)) * D ^ 2 := by
        have h5 : r ^ 2 / M ≤ r ^ 2 / (M * d ^ 2) * D ^ 2 := by
          have e2 : r ^ 2 / M = r ^ 2 / (M * d ^ 2) * d ^ 2 := by field_simp
          rw [e2]; gcongr
        have h6 : (∑ j, v j) ^ 2 / M ≤ r ^ 2 / M := by rw [hTsq]; gcongr; linarith
        linarith
      set g := (gauss 0 + 14 / 100 * (r / s) ^ 2) / s with hgdef
      have hg0 : 0 ≤ g := by positivity
      have h8 : 2 * S * g
          ≤ 2 * ((1 + r ^ 2 / (M * d ^ 2)) * D ^ 2) * g := by
        have hS0 : 0 ≤ S := by linarith [sq_nonneg d, (by positivity : 0 ≤ (∑ j, v j) ^ 2 / M)]
        have : 0 ≤ gauss 0 := by linarith [hg.1]
        gcongr
      have h9 : √(3 / (M + 1)) ≤ √(3 / (M + 1)) / d ^ 2 * D ^ 2 := by
        have e2 : √(3 / (M + 1)) = √(3 / (M + 1)) / d ^ 2 * d ^ 2 := by field_simp
        conv_lhs => rw [e2]
        gcongr
      have h10 : 3 * (D * F) ≤ G * D ^ 2 := by
        have := mul_le_mul_of_nonneg_right hG (sq_nonneg D)
        linarith
      refine le_of_mul_le_mul_left (a := D) ?_ hDp
      linarith
    -- the swap bound
    have hsw1 := hsw x hx0 hx1 hxA (h / D) (by positivity)
    have e1 : PD v = avgPerm (fun σ => if |lin x (wt σ)| < h / D then (1 : ℝ) else 0) := by
      unfold PD
      congr 1
      funext σ
      have : |lin v (wt σ)| < |∑ j, v j| ↔ |lin x (wt σ)| < h / D := by
        rw [hxl, abs_mul, abs_of_pos hDp, lt_div_iff₀ hDp, mul_comm, ← hh]
      simp only [this]
    rw [← e1, eN, ← hF, ← hc] at hsw1
    have hlow := Sharp.lower_bound_sharp hb.1 i v hvabs hT1.le
    have hf0 := Sharp.dens_zero_near hb.1 (s := 1) (r := r) one_pos (by rw [hnorm]; norm_num) hr
      (by linarith)
    rw [one_mul, div_one] at hf0
    have hf1 : gauss 0 - 14 / 100 * r ^ 2 ≤ dens b 0 := by
      linarith [(abs_le.1 hf0).1, hg.1]
    have hPC : 2 * (gauss 0 - 14 / 100 * r ^ 2) * h ≤ PC v := by
      refine le_trans ?_ hlow
      rw [← hh]
      gcongr
    have k1 : (3 * c * F + T) * (h / D + δ) ≤ (c * G + T / d) * h + (c * G + T) * δ := by
      have j1 : 3 * c * F * (h / D) ≤ c * G * h := by
        have : 3 * c * F * (h / D) = c * (3 * F) * h / D := by ring
        rw [this, div_le_iff₀ hDp]
        calc c * (3 * F) * h ≤ c * (G * D) * h := by gcongr
          _ = _ := by ring
      have j2 : T * (h / D) ≤ T / d * h := by
        have : T / d * h = T * (h / d) := by ring
        rw [this]; gcongr
      have j3 : 3 * c * F * δ ≤ c * G * δ := by
        have : 3 * F ≤ G := hF1.trans (mul_le_of_le_one_right hG0 hD1)
        calc 3 * c * F * δ = c * (3 * F) * δ := by ring
          _ ≤ _ := by gcongr
      linarith
    have k2 : PD v ≤ (c * G + T / d) / (1 - η) * h + P0 := by
      have e2 : (c * G + T / d) / (1 - η) * h + P0
          = ((c * G + T / d) * h + (c * G + T) * δ + R) / (1 - η) := by rw [hP0]; ring
      rw [e2, le_div_iff₀ h1η]
      linarith
    have k3 : ((c * G + T / d) / (1 - η) - 2 * (gauss 0 - 14 / 100 * r ^ 2)) * h ≤ Z * b i :=
      mul_le_mul hZ hT1.le h0 hZ0
    linarith
  have := sum_part_all (m := n + 1 + 1) hm hb hnorm hZ0 hP00 hpart
  rw [eN] at this
  exact this

end Comparison

end Shepp
