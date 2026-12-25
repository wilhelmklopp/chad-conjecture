import Shepp.Ceiling.ExplicitSmall

/-! # The harmonic ceiling with an explicit constant -/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

namespace Comparison

theorem theta_facts {m : ℕ} (hm : 1024 ≤ m) :
    0 < (m : ℝ) ^ (-(1 / 24) : ℝ) ∧ (m : ℝ) ^ (-(1 / 24) : ℝ) ≤ 3 / 4 ∧
      ((m : ℝ) ^ (-(1 / 24) : ℝ)) ^ 24 * m = 1 ∧
      ((m : ℝ) ^ (-(1 / 24) : ℝ)) ^ 6 = (m : ℝ) ^ (-(1 / 4) : ℝ) ∧
      ((m : ℝ) ^ (-(1 / 24) : ℝ)) ^ 3 = (m : ℝ) ^ (-(1 / 8) : ℝ) := by
  have hmR : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set θ := (m : ℝ) ^ (-(1 / 24) : ℝ) with hθ
  have hpow : ∀ k : ℕ, θ ^ k = (m : ℝ) ^ (-((k : ℝ) / 24)) := fun k => by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    congr 1; ring
  have h0 : 0 < θ := Real.rpow_pos_of_pos hm0 _
  have h24 : θ ^ 24 * m = 1 := by
    have e : (-(((24 : ℕ) : ℝ) / 24)) = (-1 : ℝ) := by norm_num
    rw [hpow 24, e, Real.rpow_neg_one]
    exact inv_mul_cancel₀ hm0.ne'
  refine ⟨h0, ?_, h24, ?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ h0.le (by norm_num) (by norm_num : (24 : ℕ) ≠ 0)).1 ?_
    have h1 : θ ^ 24 * 1024 ≤ 1 := by rw [← h24]; gcongr
    have h2 : (1 : ℝ) / 1024 ≤ (3 / 4) ^ 24 := by norm_num
    linarith
  · rw [hpow 6]; congr 1; norm_num
  · rw [hpow 3]; congr 1; norm_num

/-- The error in the step from `m` to `m + 1` kicks. -/
noncomputable def err (m : ℕ) : ℝ :=
  if m < 1024 then √((m : ℝ) + 1)
  else 8 * (m : ℝ) ^ (-(1 / 24) : ℝ) + 37 * (m : ℝ) ^ (-(1 / 8) : ℝ)

theorem norm_bound (hm : 1024 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) :
    Fd b - Fc b ≤ 8 * (m : ℝ) ^ (-(1 / 24) : ℝ) + 37 * (m : ℝ) ^ (-(1 / 8) : ℝ) := by
  obtain ⟨h0, h1, h24, h6, h3⟩ := theta_facts hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [← h3, sub_eq_sum_part]
  have hdir := part_le_direct (by omega : 1 ≤ n + 1) hb
  rw [← h6] at hdir
  set θ := ((n + 1 : ℕ) : ℝ) ^ (-(1 / 24) : ℝ)
  have hθ : θ ^ 24 * ((n : ℝ) + 1) = 1 := by push_cast at h24; exact h24
  obtain ⟨p, -, hp⟩ := exists_max_image (univ : Finset (Fin (n + 1 + 1))) b ⟨0, mem_univ 0⟩
  rcases le_or_gt (3 / 5 * θ ^ 7) (b p) with h | h
  · exact large_case hm hb hnorm h0 h1 hθ (fun i => hp i (mem_univ i)) h hdir
  · exact small_case hm hb hnorm h0 h1 hθ fun i => (hp i (mem_univ i)).trans h.le

/-- The increments for integer times exceed those for uniform times by at most `err m`. -/
theorem Fd_le_err (m : ℕ) (b : Fin (m + 1) → ℝ) (_ : 1 ≤ m) (hb : Generic b) :
    Fd b ≤ Fc b + err m := by
  unfold err
  split_ifs with h
  · linarith [sub_le_sqrt hb]
  · have hs : 0 < ∑ j, b j ^ 2 := sum_pos (fun j _ => pow_pos (hb.1 j) 2) univ_nonempty
    have hc : 0 < (√(∑ j, b j ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hs)
    have := norm_bound (not_lt.1 h) (generic_smul hc hb) (by
      simp only [mul_pow]
      rw [← mul_sum, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne'])
    rw [sub_smul hc] at this
    linarith

theorem sum_err_small {N : ℕ} (hN : N ≤ 1023) :
    ∑ s ∈ range N, err (s + 1) / ((s : ℝ) + 2) ≤ 62 := by
  have h1 : ∑ s ∈ range N, err (s + 1) / ((s : ℝ) + 2)
      = ∑ s ∈ range N, √((s : ℝ) + 2) / ((s : ℝ) + 2) := by
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.1 hs
    unfold err
    rw [ite_eq_left (by omega)]
    congr 2
    push_cast; ring
  rw [h1]
  refine (sum_sqrt_div_le N).trans ?_
  have h2 : (N : ℝ) + 1 ≤ 32 ^ 2 := by
    have : (N : ℝ) ≤ 1023 := by exact_mod_cast hN
    linarith
  have h3 : √((N : ℝ) + 1) ≤ 32 := Real.sqrt_le_iff.2 ⟨by norm_num, h2⟩
  linarith

theorem sum_err_le (N : ℕ) :
    ∑ s ∈ range N, err (s + 1) / ((s : ℝ) + 2) ≤ 661 / 2 := by
  rcases le_or_gt N 1023 with h | h
  · linarith [sum_err_small h]
  obtain ⟨K, rfl⟩ : ∃ K, N = 1023 + K := ⟨N - 1023, by omega⟩
  clear h
  rw [sum_range_add]
  have h1 := sum_err_small (le_refl 1023)
  have h2 : ∑ x ∈ range K, err (1023 + x + 1) / (((1023 + x : ℕ) : ℝ) + 2)
      = 8 * ∑ j ∈ range K, ((1024 + j : ℕ) : ℝ) ^ (-(1 / 24) : ℝ) / (((1024 + j : ℕ) : ℝ) + 1)
        + 37 * ∑ j ∈ range K, ((1024 + j : ℕ) : ℝ) ^ (-(1 / 8) : ℝ)
          / (((1024 + j : ℕ) : ℝ) + 1) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have e : 1023 + j + 1 = 1024 + j := by omega
    have e2 : ((1023 + j : ℕ) : ℝ) + 2 = ((1024 + j : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e, e2]
    unfold err
    rw [ite_eq_right (by omega)]
    ring
  have h3 := sum_rpow_div_le (s := 1 / 24) (by norm_num) (by norm_num) (M := 1024) (by norm_num) K
  have h4 := sum_rpow_div_le (s := 1 / 8) (by norm_num) (by norm_num) (M := 1024) (by norm_num) K
  obtain ⟨f0, f1, -, -, f3⟩ := theta_facts (le_refl 1024)
  have f4 : ((1024 : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) ≤ 841 / 2000 := by
    have g0 : 0 < ((1024 : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    refine (pow_le_pow_iff_left₀ g0.le (by norm_num) (by norm_num : (8 : ℕ) ≠ 0)).1 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h2]
  linarith

end Comparison

/-- **The harmonic ceiling with an explicit constant.** For every symmetric law without atoms and
every `n`, `E N_n ≤ 2 (1/2 + 1/3 + … + 1/(n+1)) + 665`. -/
theorem expectedZeros_le_harmonic_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hatom : ∀ x, μ {x} = 0) (hsymm : μ.map (fun x => -x) = μ) (n : ℕ) :
    expectedZeros μ n ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) + 665 := by
  have h := expectedZeros_le_of_err Comparison.Fd_le_err Comparison.sum_err_le μ hatom hsymm n
  linarith

end Shepp

