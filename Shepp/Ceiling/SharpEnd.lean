import Shepp.Ceiling.SharpRows

/-!
# Very many magnitudes

For `m ≥ 2 ^ 40` the error is at most `4 m ^ (-2/9)`.
-/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

namespace Comparison

set_option maxHeartbeats 1600000 in
theorem end_norm (hn : 2 ^ 40 ≤ n + 1 + 1) {b : Fin (n + 1 + 1 + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) {θ : ℝ} (h0 : 0 < θ) (hθ : θ ^ 18 * ((n : ℝ) + 2) = 1) :
    ∑ i, part b i ≤ 4 * θ ^ 4 := by
  have hm : 64 ≤ n + 1 + 1 := le_trans (by norm_num) hn
  have eN : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have hMb : (2 : ℝ) ^ 40 ≤ (n : ℝ) + 2 := by rw [← eN]; exact_mod_cast hn
  clear hn
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (n : ℝ) + 2 := ⟨_, rfl⟩
  have hM3 : (n : ℝ) + 3 = M + 1 := by rw [hM]; ring
  rw [← hM] at hθ hMb
  have hMp : 0 < M := lt_of_lt_of_le (by positivity) hMb
  have hI : 1 / M = θ ^ 18 := by rw [div_eq_iff hMp.ne']; exact hθ.symm
  have h1 : θ ≤ 2144 / 10000 := by
    refine (pow_le_pow_iff_left₀ h0.le (by norm_num) (by norm_num : (18 : ℕ) ≠ 0)).1 ?_
    rw [← hI]
    calc 1 / M ≤ 1 / 2 ^ 40 := by gcongr
      _ ≤ _ := by norm_num
  have hW : √M = 1 / θ ^ 9 := by
    have e : M = (1 / θ ^ 9) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul]
      rw [eq_div_iff (by positivity), show 9 * 2 = 18 by norm_num]; linarith
    rw [e]; exact Real.sqrt_sq (by positivity)
  obtain ⟨x, hx⟩ : ∃ x, x = θ ^ 4 := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 2114 / 1000000 := by
    rw [hx]; exact (pow_le_pow_left₀ h0.le h1 4).trans (by norm_num)
  have pw : ∀ k : ℕ, θ ^ (4 + k) ≤ (2144 / 10000) ^ k * x := fun k => by
    rw [pow_add, hx, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le h1 k) (by positivity)
  have p5 := pw 1
  have p7 := pw 3
  have p8 := pw 4
  have p9 := pw 5
  have p11 := pw 7
  have p16 := pw 12
  have p18 := pw 14
  norm_num at p5 p7 p8 p9 p11 p16 p18
  have t2 : θ ^ 2 ≤ 46 / 1000 := (pow_le_pow_left₀ h0.le h1 2).trans (by norm_num)
  obtain ⟨p, -, hp⟩ := exists_max_image (univ : Finset (Fin (n + 1 + 1 + 1))) b ⟨0, mem_univ 0⟩
  rw [← hx]
  rcases le_or_gt (θ ^ 2 / 2) (b p) with h' | h'
  · have h2 := large_bound_one hm hb hnorm (t := θ ^ 6) (r := θ ^ 2 / 2)
      (K := 12516 / 10000 * (1 / (θ ^ 2 / 2) + 2 * (θ ^ 2 / 2))) (by positivity)
      (by rw [← hM]; have : (θ ^ 6) ^ 3 = θ ^ 18 := by ring
          rw [this, hθ]) (fun i => hp i (mem_univ i)) (by positivity) (by linarith) h' (by
        have : 40 ≤ 1 / (θ ^ 2 / 2) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have : 0 < θ ^ 2 := by positivity
        linarith) le_rfl
    rw [← hM, hW] at h2
    refine h2.trans ?_
    have e : θ ^ 6 * (12516 / 10000 * (1 / (θ ^ 2 / 2) + 2 * (θ ^ 2 / 2))) + 1 / (M * (θ ^ 2 / 2))
        + (2 / (M * (θ ^ 2 / 2)) + 1 / M) * (81 / 100 * (1 / θ ^ 9))
        = 12516 / 10000 * (2 * θ ^ 4 + θ ^ 8) + (1 / M) * (2 / θ ^ 2)
          + ((1 / M) * (4 / θ ^ 2) + 1 / M) * (81 / 100 * (1 / θ ^ 9)) := by
      field_simp
      try ring
    rw [e, hI]
    have e2 : 12516 / 10000 * (2 * θ ^ 4 + θ ^ 8) + θ ^ 18 * (2 / θ ^ 2)
          + (θ ^ 18 * (4 / θ ^ 2) + θ ^ 18) * (81 / 100 * (1 / θ ^ 9))
        = 12516 / 10000 * (2 * θ ^ 4 + θ ^ 8) + 2 * θ ^ 16 + 81 / 100 * (4 * θ ^ 7 + θ ^ 9) := by
      field_simp
      try ring
    rw [e2, ← hx]
    linarith
  · have hA2 : (51 / 100 * θ ^ 2) ^ 2 = 2601 / 10000 * x := by rw [hx]; ring
    have hr2 : (θ ^ 2 / 2) ^ 2 = x / 4 := by rw [hx]; ring
    have hMx : 1 / M ≤ x / 1000000 := by rw [hI]; linarith
    have hMi : 0 < 1 / M := by positivity
    have hg := Sharp.gauss_zero_bounds
    set g := gauss 0
    -- the loss of the weight
    have hT : Swap.lossT (n + 1 + 1) (51 / 100 * θ ^ 2) (101 / 100) ≤ 128 / 100 * x := by
      unfold Swap.lossT
      rw [eN, ← hM, hW, hA2]
      have e1 : 51 / 100 * θ ^ 2 / (1 / θ ^ 9) = 51 / 100 * θ ^ 11 := by field_simp
      have e2 : 51 / 100 * θ ^ 2 / M = 51 / 100 * θ ^ 2 * (1 / M) := by ring
      have e3 : 36 * (51 / 100 * θ ^ 2) / (M + 1) ≤ 36 * (51 / 100 * θ ^ 2) * (1 / M) := by
        rw [div_eq_mul_one_div]; gcongr; linarith
      have e4 : 288 * (51 / 100 * θ ^ 2) ^ 3 / (M + 1) ≤ 288 * (51 / 100 * θ ^ 2) ^ 3 * (1 / M) := by
        rw [div_eq_mul_one_div]; gcongr; linarith
      have e5 : (51 / 100 * θ ^ 2) ^ 3 ≤ 1 / 70000 := by
        have : (51 / 100 * θ ^ 2) ^ 3 ≤ (51 / 100 * (46 / 1000)) ^ 3 := by gcongr
        refine this.trans (by norm_num)
      have e6 : θ ^ 2 * (1 / M) ≤ 46 / 1000 * (x / 1000000) := by gcongr
      have e7 : (51 / 100 * θ ^ 2) ^ 3 * (1 / M) ≤ 1 / 70000 * (x / 1000000) := by gcongr
      have e8 : 6 / 5 * (1 + 2 / M) * (2601 / 10000 * x) ≤ 3122 / 10000 * x := by
        have : 2 / M ≤ 1 / 10000 := by
          have : 2 / M = 2 * (1 / M) := by ring
          rw [this]; linarith
        nlinarith
      rw [e1, e2]
      linarith
    -- the parameters
    have hexp : Real.exp (-(2 / (9 * (51 / 100 * θ ^ 2) ^ 2))) ≤ 265 * θ ^ 20 := by
      rw [hA2]
      obtain ⟨y, hy⟩ : ∃ y, y = 2 / (9 * (2601 / 10000 * x)) := ⟨_, rfl⟩
      have hy0 : 0 < y := by rw [hy]; positivity
      rw [← hy, Real.exp_neg]
      have h3 := Real.pow_div_factorial_le_exp y hy0.le 5
      have h4 : (Real.exp y)⁻¹ ≤ (y ^ 5 / (Nat.factorial 5 : ℝ))⁻¹ := inv_anti₀ (by positivity) h3
      refine h4.trans ?_
      have e : (y ^ 5 / (Nat.factorial 5 : ℝ))⁻¹ = 120 * (9 * 2601 / 20000) ^ 5 * x ^ 5 := by
        rw [hy]; simp only [Nat.factorial]; field_simp; try norm_num
      rw [e, hx]
      have : (θ ^ 4) ^ 5 = θ ^ 20 := by ring
      rw [this]
      gcongr
      norm_num
    have hsw0 := swapBound_weighted hm (A := 51 / 100 * θ ^ 2) (η := x) (s := 101 / 100) (by positivity)
      (by rw [hA2]; linarith) hx0 (by linarith) (by norm_num) (by rw [hA2]; linarith)
    rw [eN, ← hM] at hsw0
    have hsw : SwapBound (n + 1 + 1) (51 / 100 * θ ^ 2) x (128 / 100 * x)
        (4 * (51 / 100 * θ ^ 2) / (M + 1)) (5 / (4 * M * x) + 265 * θ ^ 20) :=
      hsw0.mono hT (by linarith) (by positivity)
    have h2 := small_gen hm hb hnorm (r := θ ^ 2 / 2) (d := 1 - x / 4) (s := 1 - 26 / 100 * x)
      (A := 51 / 100 * θ ^ 2) (η := x) (T := 128 / 100 * x) (δ := 4 * (51 / 100 * θ ^ 2) / (M + 1))
      (R := 5 / (4 * M * x) + 265 * θ ^ 20) (G := 2 * g + 44 / 100 * x) (Z := 32 / 10 * x)
      (by positivity) (fun i => (hp i (mem_univ i)).trans h'.le) (by linarith) (by
        rw [← hM, hr2]; nlinarith) (by linarith) (by rw [hr2]; nlinarith) (by linarith) (by
        rw [← hM]
        have k1 : (1 + 1 / M) * (θ ^ 2 / 2) ≤ (1 + 1 / 1000) * (θ ^ 2 / 2) := by gcongr; linarith
        have k2 : 51 / 100 * θ ^ 2 * (999 / 1000) ≤ 51 / 100 * θ ^ 2 * (1 - x / 4) := by
          gcongr; linarith
        have : 0 < θ ^ 2 := by positivity
        linarith) hx0 (by linarith) (by positivity) (by positivity) (by positivity) hsw (by
        rw [← hM, hM3]
        have d1 : 99 / 100 ≤ (1 - x / 4) ^ 2 := by nlinarith
        have k1 : (θ ^ 2 / 2) ^ 2 / (M * (1 - x / 4) ^ 2) ≤ x / 1000 := by
          rw [hr2]
          have : x / 4 / (M * (1 - x / 4) ^ 2) ≤ x / 4 / (M * (99 / 100)) := by gcongr
          refine this.trans ?_
          have e : x / 4 / (M * (99 / 100)) = 100 / 396 * x * (1 / M) := by field_simp; norm_num
          rw [e]
          nlinarith
        have k2 : (θ ^ 2 / 2 / (1 - 26 / 100 * x)) ^ 2 ≤ 26 / 100 * x := by
          rw [div_pow, hr2, div_le_iff₀ (by have : 0 < 1 - 26 / 100 * x := by linarith
                                            positivity)]
          have : 98 / 100 ≤ (1 - 26 / 100 * x) ^ 2 := by nlinarith
          nlinarith
        have k3 : (g + 14 / 100 * (θ ^ 2 / 2 / (1 - 26 / 100 * x)) ^ 2) / (1 - 26 / 100 * x)
            ≤ g + 218 / 1000 * x := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [hg.1, hg.2]
        have k4 : √(3 / (M + 1)) ≤ 1733 / 1000 * θ ^ 9 := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          have : 3 / (M + 1) ≤ 3 * (1 / M) := by rw [div_eq_mul_one_div]; gcongr; linarith
          refine this.trans ?_
          rw [hI, mul_pow]
          have : (θ ^ 9) ^ 2 = θ ^ 18 := by ring
          rw [this]
          have : 0 < θ ^ 18 := by positivity
          linarith
        have k5 : √(3 / (M + 1)) / (1 - x / 4) ^ 2 ≤ 1 / 1000 * x := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have k6 : 0 ≤ (g + 14 / 100 * (θ ^ 2 / 2 / (1 - 26 / 100 * x)) ^ 2) / (1 - 26 / 100 * x) :=
          div_nonneg (by have := hg.1; positivity) (by linarith)
        have k7 : 2 * (1 + (θ ^ 2 / 2) ^ 2 / (M * (1 - x / 4) ^ 2))
            * ((g + 14 / 100 * (θ ^ 2 / 2 / (1 - 26 / 100 * x)) ^ 2) / (1 - 26 / 100 * x))
            ≤ 2 * (1 + x / 1000) * (g + 218 / 1000 * x) := by gcongr
        nlinarith [hg.2]) (by
        rw [← hM, hr2]
        have k1 : 128 / 100 * x / (1 - x / 4) ≤ 1282 / 1000 * x := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have k2 : (1 + 1 / M) * (2 * g + 44 / 100 * x) ≤ (1 + x / 1000000) * (2 * g + 44 / 100 * x) := by
          have := hg.1
          gcongr
        have k3 : ((1 + 1 / M) * (2 * g + 44 / 100 * x) + 128 / 100 * x / (1 - x / 4)) / (1 - x)
            ≤ 2 * g + 312 / 100 * x := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [hg.1, hg.2]
        linarith) (by positivity)
    rw [← hM, hW] at h2
    refine h2.trans ?_
    have hc : (1 + 1 / M) * (2 * g + 44 / 100 * x) + 128 / 100 * x ≤ 14 / 10 := by
      have : (1 + 1 / M) ≤ 1001 / 1000 := by linarith
      nlinarith [hg.1, hg.2]
    have hd1 : 4 * (51 / 100 * θ ^ 2) / (M + 1) ≤ 204 / 100 * θ ^ 20 := by
      have : 4 * (51 / 100 * θ ^ 2) / (M + 1) ≤ 4 * (51 / 100 * θ ^ 2) * (1 / M) := by
        rw [div_eq_mul_one_div]; gcongr; linarith
      refine this.trans (le_of_eq ?_)
      rw [hI]; ring
    have hR : 5 / (4 * M * x) = 5 / 4 * θ ^ 14 := by
      have : 5 / (4 * M * x) = 5 / 4 * (1 / M) / x := by field_simp
      rw [this, hI, hx]; field_simp
    have hP : ((1 + 1 / M) * (2 * g + 44 / 100 * x) + 128 / 100 * x)
          * (4 * (51 / 100 * θ ^ 2) / (M + 1)) + (5 / (4 * M * x) + 265 * θ ^ 20)
        ≤ 5 / 4 * θ ^ 14 + 268 * θ ^ 20 := by
      rw [hR]
      have : ((1 + 1 / M) * (2 * g + 44 / 100 * x) + 128 / 100 * x)
          * (4 * (51 / 100 * θ ^ 2) / (M + 1)) ≤ 14 / 10 * (204 / 100 * θ ^ 20) := by
        gcongr
      have : 0 < θ ^ 20 := by positivity
      linarith
    have hP2 : (((1 + 1 / M) * (2 * g + 44 / 100 * x) + 128 / 100 * x)
          * (4 * (51 / 100 * θ ^ 2) / (M + 1)) + (5 / (4 * M * x) + 265 * θ ^ 20)) / (1 - x)
          * (81 / 100 * (1 / θ ^ 9))
        ≤ (5 / 4 * θ ^ 14 + 268 * θ ^ 20) / (99 / 100) * (81 / 100 * (1 / θ ^ 9)) := by
      have h9 : 99 / 100 ≤ 1 - x := by linarith
      gcongr
    have e : (5 / 4 * θ ^ 14 + 268 * θ ^ 20) / (99 / 100) * (81 / 100 * (1 / θ ^ 9))
        = 9 / 11 * (5 / 4 * θ ^ 5 + 268 * θ ^ 11) := by field_simp; try ring
    rw [e] at hP2
    linarith

theorem end_bound (hm : 2 ^ 40 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) :
    Fd b ≤ Fc b + 4 * (m : ℝ) ^ (-(2 / 9) : ℝ) := by
  have h64 : 64 ≤ m := le_trans (by norm_num) hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 + 1 := ⟨m - 2, by omega⟩
  obtain ⟨c, hc, hb', hnorm⟩ := exists_norm hb
  have eN : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hpow : ∀ k : ℕ, (((n : ℝ) + 2) ^ (-(1 / 18) : ℝ)) ^ k = ((n : ℝ) + 2) ^ (-((k : ℝ) / 18)) :=
    fun k => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
      congr 1; ring
  have H := end_norm hm hb' hnorm (θ := ((n : ℝ) + 2) ^ (-(1 / 18) : ℝ)) (Real.rpow_pos_of_pos hN _) (by
    rw [hpow 18, show (-(((18 : ℕ) : ℝ) / 18)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    exact inv_mul_cancel₀ hN.ne')
  rw [← sub_eq_sum_part, sub_smul hc b, hpow 4] at H
  rw [eN]
  have e : (-(((4 : ℕ) : ℝ) / 18)) = (-(2 / 9) : ℝ) := by norm_num
  rw [e] at H
  linarith

end Comparison

/-- The induction from `2 ^ 40` magnitudes on. -/
theorem Bd.end {C : ℝ} (h : Bd (2 ^ 40) C) (j : ℕ) : Bd (2 ^ 40 + j) (C + 2 / 25) := by
  have key : ∀ j : ℕ, Bd (2 ^ 40 + j) (C + 4 * ∑ s ∈ range j,
      ((2 ^ 40 + s : ℕ) : ℝ) ^ (-(2 / 9) : ℝ) / (((2 ^ 40 + s : ℕ) : ℝ) + 1)) := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have h1 := ih.step (by omega) fun b hb => Comparison.end_bound (by omega) hb
      refine Bd.mono h1 (le_of_eq ?_)
      rw [sum_range_succ]; ring
  refine (key j).mono ?_
  have h1 := sum_rpow_div_le (s := 2 / 9) (by norm_num) (by norm_num) (M := 2 ^ 40) (by norm_num) j
  have h2 : ((2 ^ 40 : ℕ) : ℝ) ^ (-(2 / 9) : ℝ) ≤ 22 / 10000 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (9 : ℕ) ≠ 0)).1 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (-(2 / 9) * ((9 : ℕ) : ℝ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
    push_cast
    norm_num
  have h3 : ((2 ^ 40 : ℕ) : ℝ) ^ (-(2 / 9) : ℝ) / (2 / 9) ≤ 99 / 10000 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  linarith

end Shepp
