import Shepp.Ceiling.ExplicitLarge2

/-! # Only small magnitudes: the error with explicit constants -/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

namespace SmallEntries

theorem small_arith {θ M h d F c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 3 / 4) (hM0 : 0 ≤ M)
    (hM : M ≤ 703 / 1000) (h0 : 0 ≤ h) (hd0 : 0 < d) (hd1 : d ≤ 1) (hd : 1 - θ ^ 3 / 50 ≤ d ^ 2)
    (hF0 : 0 ≤ F) (hF : d * F ≤ 2 / 3 * M * (1 + θ ^ 3 / 3) + θ ^ 3 / 9) (hc0 : 0 ≤ c)
    (hc : c ≤ 5 / 4 * θ ^ 31) :
    (1 + 2 * (2 / 3 * θ)) * (3 * (1 + θ ^ 24) * F) * (h / d + c)
      ≤ 2 * M * h + h * (15 / 8 * θ + 3 * θ ^ 3) + 9 * θ ^ 31 := by
  obtain ⟨t, ht⟩ : ∃ t, t = θ ^ 3 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 27 / 64 := by
    rw [ht]; exact (pow_le_pow_left₀ hθ0.le hθ1 3).trans (by norm_num)
  have h24 : θ ^ 24 ≤ t / 100 := by
    have := Comparison.pow_le_mul hθ0 hθ1 21
    rw [ht]
    norm_num at this
    have h3 : 0 < θ ^ 3 := by positivity
    linarith
  have h24' : 0 < θ ^ 24 := by positivity
  rw [← ht] at hd hF ⊢
  obtain ⟨G, hG⟩ : ∃ G, G = 3 * F / d := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hFG : 3 * F = G * d := by rw [hG]; field_simp
  have hG1 : G ≤ 2 * M + t := by
    have h1 : G * d ^ 2 ≤ (2 * M + t) * d ^ 2 := by
      have h2 : G * d ^ 2 = 3 * (d * F) := by
        calc G * d ^ 2 = (G * d) * d := by ring
          _ = 3 * F * d := by rw [hFG]
          _ = _ := by ring
      have h3 : (2 * M + t) * (1 - t / 50) ≤ (2 * M + t) * d ^ 2 := by gcongr
      nlinarith [mul_nonneg hM0 ht0.le]
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hF1 : 3 * F ≤ 2 := by
    rw [hFG]
    calc G * d ≤ G * 1 := by gcongr
      _ ≤ 2 := by linarith
  have e : (1 + 2 * (2 / 3 * θ)) * (3 * (1 + θ ^ 24) * F) * (h / d + c)
      = (1 + 4 / 3 * θ) * ((1 + θ ^ 24) * G) * h
        + (1 + 4 / 3 * θ) * (1 + θ ^ 24) * (3 * F) * c := by
    rw [hG]; field_simp; ring
  have b1 : (1 + θ ^ 24) * G ≤ 2 * M + 11 / 10 * t := by
    calc (1 + θ ^ 24) * G ≤ (1 + t / 100) * (2 * M + t) := by gcongr
      _ ≤ _ := by nlinarith
  have b2 : (1 + 4 / 3 * θ) * ((1 + θ ^ 24) * G) ≤ 2 * M + 15 / 8 * θ + 3 * t := by
    calc (1 + 4 / 3 * θ) * ((1 + θ ^ 24) * G) ≤ (1 + 4 / 3 * θ) * (2 * M + 11 / 10 * t) := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hθ1 ht0.le]
  have b3 : (1 + 4 / 3 * θ) * (1 + θ ^ 24) * (3 * F) * c ≤ 9 * θ ^ 31 := by
    calc (1 + 4 / 3 * θ) * (1 + θ ^ 24) * (3 * F) * c
        ≤ 2 * (101 / 100) * 2 * (5 / 4 * θ ^ 31) := by
          gcongr <;> linarith
      _ ≤ _ := by
          have : 0 < θ ^ 31 := by positivity
          linarith
  rw [e]
  have b4 := mul_le_mul_of_nonneg_right b2 h0
  linarith

set_option maxHeartbeats 1000000 in
/-- One pivotal kick when all magnitudes are at most `(3/5) θ ^ 7`. -/
theorem small_index {k : ℕ} (hk : 1024 ≤ k + 1) (v : Fin (k + 1) → ℝ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 3 / 4) (hθ : θ ^ 24 * ((k : ℝ) + 1) = 1) (hv : ∀ j, v j ≠ 0)
    (hvr : ∀ j, |v j| ≤ 3 / 5 * θ ^ 7) (hD1 : 1 - (3 / 5 * θ ^ 7) ^ 2 ≤ ∑ j, v j ^ 2)
    (hD2 : ∑ j, v j ^ 2 + (∑ j, v j) ^ 2 ≤ 1) (hT : |∑ j, v j| ≤ 3 / 5 * θ ^ 7) :
    PD v - PC v ≤ |∑ j, v j| * (15 / 8 * θ + 4 * θ ^ 3) + (6 * θ ^ 13 + 9 * θ ^ 31) := by
  have hb : ∀ j, 0 < |v j| := fun j => abs_pos.2 (hv j)
  have hk6 : 6 ≤ k + 1 := by omega
  have hk1 : 1 ≤ k := by omega
  clear hk
  have h24 : θ ^ 24 = 1 / ((k + 1 : ℕ) : ℝ) := by
    push_cast; exact eq_div_of_mul_eq (by positivity) hθ
  have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  set h := |∑ j, v j| with hh
  have h0 : 0 ≤ h := abs_nonneg _
  have hTsq : (∑ j, v j) ^ 2 = h ^ 2 := (sq_abs _).symm
  set S := ∑ j, v j ^ 2 with hS
  set M := dens (fun j => |v j|) 0 with hMdef
  have hM0 : 0 ≤ M := dens_nonneg hb 0
  set r := 3 / 5 * θ ^ 7 with hr
  have hr0 : 0 < r := by positivity
  have t3 : 0 < θ ^ 3 := by positivity
  have t7 := Comparison.pow_le_mul hθ0 hθ1 4
  have t24 := Comparison.pow_le_mul hθ0 hθ1 21
  have t3' : θ ^ 3 ≤ 27 / 64 := (pow_le_pow_left₀ hθ0.le hθ1 3).trans (by norm_num)
  norm_num at t7 t24
  have hr3 : r ≤ 19 / 100 * θ ^ 3 := by rw [hr]; linarith
  have hr1 : r ≤ 81 / 1000 := by linarith
  have hrr : r ^ 2 ≤ 16 / 1000 * θ ^ 3 := by nlinarith
  have hhr : h ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 hT 2
  have hS1 : S ≤ 1 := by nlinarith [sq_nonneg (∑ j, v j)]
  -- the density at zero
  have hSs : 9965 / 10000 ≤ √S := by
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hM : M ≤ 703 / 1000 := by
    have h2 : ∑ l, |v l| ^ 2 = S := by simp only [sq_abs]; rfl
    have h1 := dens_zero_le hb (fun j => by
      rw [h2]
      have := hvr j
      linarith)
    rw [h2, ← hMdef] at h1
    have h4 : M * (9965 / 10000) ≤ M * √S := mul_le_mul_of_nonneg_left hSs hM0
    linarith
  -- the scale
  have hTm : h ^ 2 / ((k + 1 : ℕ) : ℝ) ≤ r ^ 2 / 100 := by
    rw [div_eq_mul_one_div, ← h24]
    have : θ ^ 24 ≤ 1 / 100 := by linarith
    calc h ^ 2 * θ ^ 24 ≤ r ^ 2 * (1 / 100) := by gcongr
      _ = _ := by ring
  have hTm0 : 0 ≤ h ^ 2 / ((k + 1 : ℕ) : ℝ) := by positivity
  set d := √(S - (∑ j, v j) ^ 2 / ((k + 1 : ℕ) : ℝ)) with hd
  have hge : 1 - 101 / 100 * r ^ 2 ≤ S - (∑ j, v j) ^ 2 / ((k + 1 : ℕ) : ℝ) := by
    rw [hTsq]; linarith
  have hd2 : d ^ 2 = S - (∑ j, v j) ^ 2 / ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by nlinarith)
  have hd996 : 9965 / 10000 ≤ d := Real.le_sqrt_of_sq_le (by nlinarith)
  have hdp : 0 < d := by linarith
  have hd1 : d ≤ 1 := Real.sqrt_le_one.2 (by rw [hTsq]; linarith)
  obtain ⟨x, hx, hx0, hx1, hxl⟩ := exists_center (by omega) v hdp hd2
  -- entries of x
  have hxA : ∀ j, |x j| ≤ 603 / 1000 * θ ^ 7 := by
    intro j
    rw [hx, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    have h1 : |v j - (∑ l, v l) / ((k + 1 : ℕ) : ℝ)| ≤ |v j| + |(∑ l, v l) / ((k + 1 : ℕ) : ℝ)| :=
      abs_sub _ _
    have h2 : |(∑ l, v l) / ((k + 1 : ℕ) : ℝ)| ≤ r * (1004 / 1000000) := by
      rw [abs_div, abs_of_pos hNpos, ← hh, div_eq_mul_one_div, ← h24]
      have h6 : θ ^ 24 ≤ 1003 / 1000000 + 1 / 1000000 := by
        refine (pow_le_pow_left₀ hθ0.le hθ1 24).trans (by norm_num)
      exact mul_le_mul hT (by linarith) (by positivity) hr0.le
    have h6 := hvr j
    have h7 : 603 / 1000 * θ ^ 7 * (9965 / 10000) ≤ 603 / 1000 * θ ^ 7 * d := by gcongr
    have h8 : 603 / 1000 * θ ^ 7 = 1005 / 1000 * r := by rw [hr]; ring
    rw [h8] at h7 ⊢
    linarith
  -- the mean absolute value
  set F := avgPerm fun σ => |lin x (wt σ)| with hF
  have hF0 : 0 ≤ F := avgPerm_nonneg fun σ => abs_nonneg _
  have hdF : d * F = avgPerm fun σ => |lin v (wt σ)| := by
    rw [hF, mul_avgPerm]
    congr 1
    funext σ
    rw [hxl, abs_mul, abs_of_pos hdp]
  have hint : ∫ u, |lin v u| ∂(cube (k + 1)) ≤ 2 / 3 * M * (1 + θ ^ 3 / 3) := by
    rw [integral_abs_lin]
    have hy : 2 * r * M ≤ 27 / 100 * θ ^ 3 := by nlinarith
    refine (integral_abs_lin_le hk1 hb hvr (by rw [← hMdef]; linarith)).trans ?_
    rw [← hMdef]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_div]
    simp only [sq_abs]
    rw [← hS, div_le_iff₀ (by linarith)]
    nlinarith
  have hF1 : d * F ≤ 2 / 3 * M * (1 + θ ^ 3 / 3) + θ ^ 3 / 9 := by
    rw [hdF]
    refine (avg_abs_le (by omega) v).trans (add_le_add hint ?_)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_eq_mul_one_div, ← h24]
    have h18 : θ ^ 18 ≤ 1 / 162 := (pow_le_pow_left₀ hθ0.le hθ1 18).trans (by norm_num)
    calc 2 * (S + (∑ j, v j) ^ 2) * θ ^ 24 ≤ 2 * 1 * θ ^ 24 := by gcongr
      _ = 2 * θ ^ 18 * θ ^ 6 := by ring
      _ ≤ 2 * (1 / 162) * θ ^ 6 := by gcongr
      _ = (θ ^ 3 / 9) ^ 2 := by ring
  -- the swap bound
  have hswap := by
    classical
    exact Swap.main (x := x) (A := 603 / 1000 * θ ^ 7) (ℓ := h / d) (η := 2 / 3 * θ) hk6 hx0 hx1 hxA
      (by positivity) (by positivity) (by linarith) (fun y => if |y| < h / d then 1 else 0)
      (fun y hy => by simp [hy]) (fun y hy => by simp [hy])
  have e1 : PD v = avgPerm (fun σ => if |lin x (wt σ)| < h / d then 1 else 0) := by
    unfold PD
    congr 1
    funext σ
    have : |lin v (wt σ)| < |∑ j, v j| ↔ |lin x (wt σ)| < h / d := by
      rw [hxl, abs_mul, abs_of_pos hdp, lt_div_iff₀ hdp, mul_comm, ← hh]
    simp only [this]
  rw [← e1, ← h24, ← hF] at hswap
  have hc : 2 * (603 / 1000 * θ ^ 7) / (((k + 1 : ℕ) : ℝ) + 1) ≤ 5 / 4 * θ ^ 31 := by
    have h1 : 2 * (603 / 1000 * θ ^ 7) / (((k + 1 : ℕ) : ℝ) + 1)
        ≤ 2 * (603 / 1000 * θ ^ 7) / ((k + 1 : ℕ) : ℝ) := by gcongr; linarith
    refine h1.trans ?_
    rw [div_eq_mul_one_div, ← h24]
    have : 0 < θ ^ 31 := by positivity
    calc 2 * (603 / 1000 * θ ^ 7) * θ ^ 24 = 2 * (603 / 1000) * θ ^ 31 := by ring
      _ ≤ _ := by linarith
  have hup := small_arith hθ0 hθ1 hM0 hM h0 hdp hd1
    (by rw [hd2]; linarith) hF0 hF1 (by positivity) hc
  have hlow := lower_bound v hv
  rw [← hh, ← hMdef] at hlow
  have h13 : 11 * (603 / 1000 * θ ^ 7) ^ 2 / (2 / 3 * θ) ≤ 6 * θ ^ 13 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 < θ ^ 14 := by positivity
    calc 11 * (603 / 1000 * θ ^ 7) ^ 2 = 11 * (603 / 1000) ^ 2 * θ ^ 14 := by ring
      _ ≤ 4 * θ ^ 14 := by gcongr; norm_num
      _ = _ := by ring
  have hlow2 : 2 * M * h - h * θ ^ 3 ≤ 2 * h * ((1 - 2 * h * M) * M) := by
    have h1 : 4 * (M * M) * h ≤ θ ^ 3 := by
      have h2 : M * M ≤ 1 := by nlinarith
      nlinarith
    nlinarith
  linarith

end SmallEntries

namespace Comparison

/-- The comparison when all magnitudes are at most `(3/5) θ ^ 7`. -/
theorem small_case (hn : 1024 ≤ n + 1) {b : Fin (n + 1 + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 3 / 4)
    (hθ : θ ^ 24 * ((n : ℝ) + 1) = 1) (hr : ∀ i, b i ≤ 3 / 5 * θ ^ 7) :
    ∑ i, part b i ≤ 8 * θ + 37 * θ ^ 3 := by
  classical
  have h1 := sum_part_le hb univ (X := 15 / 8 * θ + 4 * θ ^ 3) (Y := 6 * θ ^ 13 + 9 * θ ^ 31)
    (D := 1) (by positivity) (by positivity) hnorm.le (fun i _ => by
      refine part_le b i _ fun e he => ?_
      set v : Fin (n + 1) → ℝ := fun j => others b i j * sg (e j) with hv
      have hbi := hb.1 i
      have hT : |∑ j, v j| < b i := he
      have hsq : ∑ l, v l ^ 2 = 1 - b i ^ 2 := by
        have : ∀ l, v l ^ 2 = b (i.succAbove l) ^ 2 := fun l => by
          rw [hv]
          simp only [others]
          rw [mul_pow, pow_two (sg _), sg_sq, mul_one]
        simp only [this]
        rw [← hnorm, Fin.sum_univ_succAbove _ i]; ring
      have hTsq : (∑ j, v j) ^ 2 ≤ b i ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT.le 2
      have hbi2 : b i ^ 2 ≤ (3 / 5 * θ ^ 7) ^ 2 := pow_le_pow_left₀ hbi.le (hr i) 2
      have h := SmallEntries.small_index hn v hθ0 hθ1 hθ
        (fun j => mul_ne_zero (hb.1 _).ne' (sg_ne_zero _))
        (fun j => by
          rw [hv]
          simp only [others]
          rw [abs_mul, abs_sg, mul_one, abs_of_pos (hb.1 _)]
          exact hr _)
        (by rw [hsq]; linarith) (by rw [hsq]; linarith) (hT.le.trans (hr i))
      refine h.trans (add_le_add (mul_le_mul_of_nonneg_right hT.le (by positivity)) le_rfl))
  rw [Real.sqrt_one, mul_one] at h1
  have hW := sqrt_mul_le hn hθ0 hθ
  have h2 : (6 * θ ^ 13 + 9 * θ ^ 31) * √(((n + 1 : ℕ) : ℝ) + 1)
      ≤ 2001 / 2000 * (6 * θ + 9 * θ ^ 19) := by
    calc (6 * θ ^ 13 + 9 * θ ^ 31) * √(((n + 1 : ℕ) : ℝ) + 1)
        = (√(((n + 1 : ℕ) : ℝ) + 1) * θ ^ 12) * (6 * θ + 9 * θ ^ 19) := by ring
      _ ≤ _ := by gcongr
  have t19 := pow_le_mul hθ0 hθ1 16
  norm_num at t19
  have t3 : 0 < θ ^ 3 := by positivity
  linarith

end Comparison

end Shepp
