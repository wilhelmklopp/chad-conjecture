import Shepp.Ceiling.ExplicitLarge

/-! # A large magnitude: the sum over all indices, with `θ = m ^ (-1/24)` -/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

namespace Comparison

theorem log_nat (k : ℕ) : 4 ^ 12 * (k + 1) ^ 12 ≤ 27 ^ 12 * 2 ^ k := by
  rcases le_or_gt k 17 with hk | hk
  · interval_cases k <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = 17 + j := ⟨k - 17, by omega⟩
    clear hk
    induction j with
    | zero => norm_num
    | succ j ih =>
      have h1 : 18 ^ 12 * (17 + (j + 1) + 1) ^ 12 ≤ 18 ^ 12 * (2 * (17 + j + 1) ^ 12) := by
        calc 18 ^ 12 * (17 + (j + 1) + 1) ^ 12 = (18 * (17 + (j + 1) + 1)) ^ 12 := by rw [mul_pow]
          _ ≤ (19 * (17 + j + 1)) ^ 12 := Nat.pow_le_pow_left (by omega) 12
          _ = 19 ^ 12 * (17 + j + 1) ^ 12 := by rw [mul_pow]
          _ ≤ (18 ^ 12 * 2) * (17 + j + 1) ^ 12 := Nat.mul_le_mul_right _ (by norm_num)
          _ = _ := by ring
      have h2 := Nat.le_of_mul_le_mul_left h1 (by norm_num)
      calc 4 ^ 12 * (17 + (j + 1) + 1) ^ 12 ≤ 4 ^ 12 * (2 * (17 + j + 1) ^ 12) :=
            Nat.mul_le_mul_left _ h2
        _ = 2 * (4 ^ 12 * (17 + j + 1) ^ 12) := by ring
        _ ≤ 2 * (27 ^ 12 * 2 ^ (17 + j)) := Nat.mul_le_mul_left _ ih
        _ = 27 ^ 12 * 2 ^ (17 + (j + 1)) := by rw [← add_assoc, pow_succ]; ring

/-- The number of dyadic scales is at most `(27/4) m ^ (1/12)`. -/
theorem log_mul_le (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ^ 24 * ((n : ℝ) + 1) = 1) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) * θ ^ 2 ≤ 27 / 4 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 n := ⟨_, rfl⟩
  rw [← hk]
  have hkn : 2 ^ k ≤ n := by
    rw [hk]; exact Nat.pow_log_le_self 2 (by omega)
  have h1 : ((2 : ℝ) ^ k) ≤ (n : ℝ) + 1 := by
    have : (((2 ^ k : ℕ)) : ℝ) ≤ n := by exact_mod_cast hkn
    push_cast at this
    linarith
  have h2 : (4 : ℝ) ^ 12 * ((k : ℝ) + 1) ^ 12 ≤ 27 ^ 12 * 2 ^ k := by exact_mod_cast log_nat k
  have h3 : (4 * (((k + 1 : ℕ) : ℝ) * θ ^ 2)) ^ 12 ≤ 27 ^ 12 := by
    push_cast
    calc (4 * (((k : ℝ) + 1) * θ ^ 2)) ^ 12 = (4 ^ 12 * ((k : ℝ) + 1) ^ 12) * θ ^ 24 := by ring
      _ ≤ (27 ^ 12 * 2 ^ k) * θ ^ 24 := by gcongr
      _ ≤ (27 ^ 12 * ((n : ℝ) + 1)) * θ ^ 24 := by gcongr
      _ = 27 ^ 12 * (θ ^ 24 * ((n : ℝ) + 1)) := by ring
      _ = 27 ^ 12 := by rw [hθ, mul_one]
  have h4 := (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (12 : ℕ) ≠ 0)).1 h3
  linarith

/-- `√(m + 1) ≤ 1.0005 θ ^ (-12)`. -/
theorem sqrt_mul_le (hn : 1024 ≤ n + 1) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : θ ^ 24 * ((n : ℝ) + 1) = 1) :
    √(((n + 1 : ℕ) : ℝ) + 1) * θ ^ 12 ≤ 2001 / 2000 := by
  have h1 : (1024 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn
  have h2 : θ ^ 24 ≤ 1 / 1024 := by
    rw [le_div_iff₀ (by norm_num), ← hθ]
    gcongr
  have h3 : √(((n + 1 : ℕ) : ℝ) + 1) ^ 2 = (n : ℝ) + 1 + 1 := by
    rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
  calc (√(((n + 1 : ℕ) : ℝ) + 1) * θ ^ 12) ^ 2
      = √(((n + 1 : ℕ) : ℝ) + 1) ^ 2 * θ ^ 24 := by ring
    _ = θ ^ 24 * ((n : ℝ) + 1) + θ ^ 24 := by rw [h3]; ring
    _ ≤ 1 + 1 / 1024 := by rw [hθ]; linarith
    _ ≤ _ := by norm_num

theorem inv_le (hn : 1024 ≤ n + 1) {θ : ℝ} (hθ : θ ^ 24 * ((n : ℝ) + 1) = 1) :
    1 / (n : ℝ) ≤ 1001 / 1000 * θ ^ 24 := by
  have h1 : (1024 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn
  have h2 : θ ^ 24 = 1 / ((n : ℝ) + 1) := eq_div_of_mul_eq (by positivity) hθ
  rw [h2, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem pow_le_mul {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 3 / 4) (j : ℕ) :
    θ ^ (3 + j) ≤ (3 / 4) ^ j * θ ^ 3 := by
  rw [pow_add, mul_comm]
  gcongr

set_option maxHeartbeats 1000000 in
/-- The comparison when the largest magnitude is at least `(3/5) θ ^ 7`. -/
theorem large_case (hn : 1024 ≤ n + 1) {b : Fin (n + 1 + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 3 / 4)
    (hθ : θ ^ 24 * ((n : ℝ) + 1) = 1) {p : Fin (n + 1 + 1)} (hp : ∀ i, b i ≤ b p)
    (hr : 3 / 5 * θ ^ 7 ≤ b p) (hdir : ∀ i, part b i ≤ 8 * θ ^ 6) :
    ∑ i, part b i ≤ 8 * θ + 37 * θ ^ 3 := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have ha := hb.1 p
  set a := b p with hadef
  set L : ℝ := ((Nat.log 2 n + 1 : ℕ) : ℝ) with hL
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hP : L * θ ^ 2 ≤ 27 / 4 := log_mul_le hn1 hθ0 hθ
  have hW := sqrt_mul_le hn hθ0 hθ
  set W := √(((n + 1 : ℕ) : ℝ) + 1) with hWdef
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hinv := inv_le hn hθ
  clear hn
  have h24 : θ ^ 24 = 1 / ((n : ℝ) + 1) := eq_div_of_mul_eq (by positivity) hθ
  set Y : ℝ := 3 * L / (((n : ℝ) + 1) * a) + 4 / ((n : ℝ) + 1) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYe : Y = θ ^ 12 * (θ ^ 12 * (3 * L / a + 4)) := by
    have : θ ^ 12 * (θ ^ 12 * (3 * L / a + 4)) = θ ^ 24 * (3 * L / a + 4) := by ring
    rw [this, h24, hY]; field_simp
  have hYW : Y * W ≤ 2001 / 2000 * (θ ^ 12 * (3 * L / a + 4)) := by
    calc Y * W = (W * θ ^ 12) * (θ ^ 12 * (3 * L / a + 4)) := by rw [hYe]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hW (by positivity)
  have t3 : 0 < θ ^ 3 := by positivity
  have t6 := pow_le_mul hθ0 hθ1 3
  have t8 := pow_le_mul hθ0 hθ1 5
  have t10 := pow_le_mul hθ0 hθ1 7
  have t12 := pow_le_mul hθ0 hθ1 9
  norm_num at t6 t8 t10 t12
  have hθ3 : θ ^ 3 ≤ 9 / 16 * θ := by
    have : θ ^ 2 ≤ (3 / 4) ^ 2 := pow_le_pow_left₀ hθ0.le hθ1 2
    calc θ ^ 3 = θ ^ 2 * θ := by ring
      _ ≤ (3 / 4) ^ 2 * θ := by gcongr
      _ = _ := by ring
  have hrest : ∑ i ∈ univ.erase p, b i ^ 2 = 1 - a ^ 2 := by
    rw [← hnorm, ← add_sum_erase univ (fun i => b i ^ 2) (mem_univ p)]; ring
  rw [← add_sum_erase univ (fun i => part b i) (mem_univ p)]
  have hpp := hdir p
  rcases le_or_gt a (1 / 4) with ha4 | ha4
  · -- no magnitude above 1/4
    have hΔ : 4 * ((1 + 2 / 7) / (n : ℝ)) ^ (1 / 3 : ℝ) ≤ 109 / 25 * θ ^ 8 := by
      have h := Insertion.cbrt_le (x := (1 + 2 / 7) / (n : ℝ)) (c := 109 / 100 * θ ^ 8)
        (by positivity) (by positivity) (by
          calc (1 + 2 / 7) / (n : ℝ) = 9 / 7 * (1 / (n : ℝ)) := by ring
            _ ≤ 9 / 7 * (1001 / 1000 * θ ^ 24) := by gcongr
            _ ≤ (109 / 100 * θ ^ 8) ^ 3 := by
              have e : (109 / 100 * θ ^ 8) ^ 3 = (109 / 100) ^ 3 * θ ^ 24 := by ring
              rw [e]
              have : 0 < θ ^ 24 := by positivity
              nlinarith)
      linarith
    have h1 := sum_part_le hb (univ.erase p) (X := 109 / 25 * θ ^ 8 / a) (Y := Y) (D := 1)
      (by positivity) hY0 (by rw [hrest]; nlinarith [sq_nonneg a]) (fun i hi => by
        have hbi := hb.1 i
        have hbip := hp i
        exact part_le_insertion hn1 hb hnorm (Ne.symm (ne_of_mem_erase hi)) (hp i) (K := 2 / 7)
          (by nlinarith) (by positivity) hΔ)
    rw [Real.sqrt_one, mul_one] at h1
    have h7 : 0 < θ ^ 7 := by positivity
    have hX : 109 / 25 * θ ^ 8 / a ≤ 109 / 15 * θ := by
      rw [div_le_iff₀ ha]
      calc 109 / 25 * θ ^ 8 = 109 / 15 * θ * (3 / 5 * θ ^ 7) := by ring
        _ ≤ _ := by gcongr
    have hZ : θ ^ 12 * (3 * L / a + 4) ≤ 135 / 4 * θ ^ 3 + 4 * θ ^ 12 := by
      have : θ ^ 12 * (3 * L / a) ≤ 135 / 4 * θ ^ 3 := by
        rw [mul_div_assoc', div_le_iff₀ ha]
        calc θ ^ 12 * (3 * L) = 3 * (L * θ ^ 2) * θ ^ 10 := by ring
          _ ≤ 3 * (27 / 4) * θ ^ 10 := by gcongr
          _ = 135 / 4 * θ ^ 3 * (3 / 5 * θ ^ 7) := by ring
          _ ≤ _ := by gcongr
      linarith
    linarith
  · -- the largest magnitude is above 1/4
    have hpos : 0 < 1 - a ^ 2 := by
      rw [← hrest]
      obtain ⟨i, hi⟩ : ∃ i, i ≠ p := exists_ne p
      exact sum_pos (fun i _ => pow_pos (hb.1 i) 2) ⟨i, mem_erase.2 ⟨hi, mem_univ _⟩⟩
    set D := 1 - a ^ 2 with hD
    have hD1 : D ≤ 1 := by rw [hD]; nlinarith [sq_nonneg a]
    set s := √D with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hpos
    have hs2 : s ^ 2 = D := Real.sq_sqrt hpos.le
    have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hD1
    set F := (univ.erase p).filter fun i => D / 2 < b i ^ 2 with hF
    have hFcard : #F ≤ 1 := by
      by_contra hc
      rw [not_le, one_lt_card] at hc
      obtain ⟨i, hi, j, hj, hij⟩ := hc
      rw [hF, mem_filter] at hi hj
      have h1 : ∑ l ∈ ({i, j} : Finset _), b l ^ 2 ≤ ∑ l ∈ univ.erase p, b l ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (by
          intro l hl
          rcases mem_insert.1 hl with rfl | hl
          · exact hi.1
          · rw [mem_singleton.1 hl]; exact hj.1) fun l _ _ => sq_nonneg _
      rw [sum_pair hij, hrest] at h1
      linarith [hi.2, hj.2]
    have hFsum : ∑ i ∈ F, part b i ≤ 8 * θ ^ 6 := by
      refine (sum_le_card_nsmul F _ _ fun i _ => hdir i).trans ?_
      rw [nsmul_eq_mul]
      have : (#F : ℝ) ≤ 1 := by exact_mod_cast hFcard
      exact mul_le_of_le_one_left (by positivity) this
    have hΔ : 4 * ((1 + 3 / D) / (n : ℝ)) ^ (1 / 3 : ℝ) ≤ 159 / 25 * θ ^ 8 / s := by
      have h := Insertion.cbrt_le (x := (1 + 3 / D) / (n : ℝ)) (c := 159 / 100 * θ ^ 8 / s)
        (by positivity) (by positivity) (by
          have h1 : 1 + 3 / D ≤ 4 / s ^ 3 := by
            have e1 : s ^ 3 ≤ D := by rw [← hs2]; nlinarith [sq_nonneg s]
            have e2 : 4 / D ≤ 4 / s ^ 3 := by gcongr
            have e3 : 1 ≤ 1 / D := by rw [le_div_iff₀ hpos]; linarith
            have e4 : 4 / D = 1 / D + 3 / D := by ring
            linarith
          calc (1 + 3 / D) / (n : ℝ) = (1 + 3 / D) * (1 / (n : ℝ)) := by ring
            _ ≤ 4 / s ^ 3 * (1001 / 1000 * θ ^ 24) := by gcongr
            _ ≤ (159 / 100) ^ 3 / s ^ 3 * θ ^ 24 := by
              have e : 4 / s ^ 3 * (1001 / 1000 * θ ^ 24) = 4004 / 1000 / s ^ 3 * θ ^ 24 := by ring
              rw [e]
              gcongr
              norm_num
            _ = _ := by ring)
      calc _ ≤ 4 * (159 / 100 * θ ^ 8 / s) := by linarith
        _ = _ := by ring
    have hsub : ∑ i ∈ (univ.erase p).filter (fun i => ¬ D / 2 < b i ^ 2), b i ^ 2 ≤ D := by
      rw [← hrest]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg (b i)
    have h1 := sum_part_le hb ((univ.erase p).filter fun i => ¬ D / 2 < b i ^ 2)
      (X := 159 / 25 * θ ^ 8 / s / a) (Y := Y) (D := D)
      (by positivity) hY0 hsub (fun i hi => by
        rw [mem_filter, not_lt] at hi
        have hbi := hb.1 i
        refine part_le_insertion hn1 hb hnorm (Ne.symm (ne_of_mem_erase hi.1)) (hp i)
          (K := 3 / D) ?_ (by positivity) hΔ
        have e1 : 3 / D * (1 - a ^ 2 - b i ^ 2) = 3 / D * (D - b i ^ 2) := by rw [hD]
        have e2 : 3 / D * (D / 2) = 3 / 2 := by field_simp
        have e3 : 3 / D * (D / 2) ≤ 3 / D * (D - b i ^ 2) := by gcongr; linarith [hi.2]
        rw [e1]
        nlinarith [sq_nonneg (a - 2 * b i), hi.2])
    have hX : 159 / 25 * θ ^ 8 / s / a * √D ≤ 636 / 25 * θ ^ 8 := by
      rw [← hs]
      have e : 159 / 25 * θ ^ 8 / s / a * s = 159 / 25 * θ ^ 8 / a := by field_simp
      rw [e, div_le_iff₀ ha]
      have : 0 < θ ^ 8 := by positivity
      nlinarith
    have hZ : θ ^ 12 * (3 * L / a + 4) ≤ 81 * θ ^ 10 + 4 * θ ^ 12 := by
      have : θ ^ 12 * (3 * L / a) ≤ 81 * θ ^ 10 := by
        rw [mul_div_assoc', div_le_iff₀ ha]
        have h10 : 0 < θ ^ 10 := by positivity
        calc θ ^ 12 * (3 * L) = 3 * (L * θ ^ 2) * θ ^ 10 := by ring
          _ ≤ 3 * (27 / 4) * θ ^ 10 := by gcongr
          _ ≤ _ := by nlinarith
      linarith
    have hsplit := sum_filter_add_sum_filter_not (univ.erase p) (fun i => D / 2 < b i ^ 2)
      (fun i => part b i)
    rw [← hF] at hsplit
    rw [← hsplit]
    linarith

end Comparison

end Shepp
