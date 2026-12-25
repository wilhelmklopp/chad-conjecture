import Shepp.Ceiling.ExplicitLargeS

/-! # A large magnitude: the sum over all indices with the sharp bounds, `θ = m ^ (-1/24)` -/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

namespace Comparison

/-- `√(m + 1) ≤ 1.001 θ ^ (-12)` for `m ≥ 512`. -/
theorem sqrt_mul_le' {M θ : ℝ} (hM : 512 ≤ M) (hθ0 : 0 < θ) (hθ : θ ^ 24 * M = 1) :
    √(M + 1) * θ ^ 12 ≤ 1001 / 1000 := by
  have h2 : θ ^ 24 ≤ 1 / 512 := by
    rw [le_div_iff₀ (by norm_num), ← hθ]
    gcongr
  have h3 : √(M + 1) ^ 2 = M + 1 := Real.sq_sqrt (by linarith)
  refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
  calc (√(M + 1) * θ ^ 12) ^ 2 = √(M + 1) ^ 2 * θ ^ 24 := by ring
    _ = θ ^ 24 * M + θ ^ 24 := by rw [h3]; ring
    _ ≤ 1 + 1 / 512 := by rw [hθ]; linarith
    _ ≤ _ := by norm_num

theorem pow_le_mul' {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ c) (i j : ℕ) :
    θ ^ (i + j) ≤ c ^ j * θ ^ i := by
  rw [pow_add, mul_comm]
  gcongr

set_option maxHeartbeats 1600000 in
/-- The comparison when the largest magnitude is at least `1.3 θ ^ 7`. -/
theorem large_case_sharp (hn : 512 ≤ n + 1 + 1) {b : Fin (n + 1 + 1 + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 7712 / 10000)
    (hθ : θ ^ 24 * ((n : ℝ) + 2) = 1) {p : Fin (n + 1 + 1 + 1)} (hp : ∀ i, b i ≤ b p)
    (hr : 13 / 10 * θ ^ 7 ≤ b p) :
    ∑ i, part b i ≤ θ + 31 / 10 * θ ^ 5 + 6 * θ ^ 7 := by
  classical
  have hM : (512 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (512 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast at this; linarith
  clear hn
  have ha := hb.1 p
  set a := b p with hadef
  have hW := sqrt_mul_le' hM hθ0 hθ
  have eN : ((n + 1 + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 + 1 := by push_cast; ring
  set W := √((n : ℝ) + 2 + 1) with hWdef
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have h24 : θ ^ 24 = 1 / ((n : ℝ) + 2) := eq_div_of_mul_eq (by positivity) hθ
  have hdir : ∀ i, part b i ≤ 2 * θ ^ 8 := fun i =>
    part_le_two hb hnorm (t := θ ^ 8) (by positivity) (by
      push_cast
      have e : (θ ^ 8) ^ 3 = θ ^ 24 := by ring
      rw [e]
      have : 0 < θ ^ 24 := by positivity
      linarith) i
  set Y : ℝ := 4 / (((n : ℝ) + 2) * a) + 4 / ((n : ℝ) + 2) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYe : Y = θ ^ 12 * (θ ^ 12 * (4 / a + 4)) := by
    have : θ ^ 12 * (θ ^ 12 * (4 / a + 4)) = θ ^ 24 * (4 / a + 4) := by ring
    rw [this, h24, hY]; field_simp
  have hYW : Y * W ≤ 1001 / 1000 * (θ ^ 12 * (4 / a + 4)) := by
    calc Y * W = (W * θ ^ 12) * (θ ^ 12 * (4 / a + 4)) := by rw [hYe]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hW (by positivity)
  have t7 : 0 < θ ^ 7 := by positivity
  have t5 : 0 < θ ^ 5 := by positivity
  have t8 := pow_le_mul' hθ0 hθ1 7 1
  have t12 := pow_le_mul' hθ0 hθ1 7 5
  have t75 := pow_le_mul' hθ0 hθ1 5 2
  have t51 := pow_le_mul' hθ0 hθ1 1 4
  norm_num at t8 t12 t75 t51
  have hrest : ∑ i ∈ univ.erase p, b i ^ 2 = 1 - a ^ 2 := by
    rw [← hnorm, ← add_sum_erase univ (fun i => b i ^ 2) (mem_univ p)]; ring
  rw [← add_sum_erase univ (fun i => part b i) (mem_univ p)]
  have hpp := hdir p
  rcases le_or_gt a (1 / 3) with ha3 | ha3
  · -- no magnitude above 1/3
    have h1 := sum_part_le hb (univ.erase p)
      (X := 2 * (7 / 10) * (894 / 1000 * θ ^ 8 * (1 + 2 * a ^ 2)) / a) (Y := Y) (D := 1)
      (by positivity) hY0 (by rw [hrest]; nlinarith [sq_nonneg a]) (fun i hi => by
        have hbi := hb.1 i
        have hbip := hp i
        have hi2 : b i ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hbi.le hbip 2
        have ha2 : a ^ 2 ≤ 1 / 9 := by nlinarith
        refine part_le_insertion_sharp hb hnorm (Ne.symm (ne_of_mem_erase hi)) (hp i)
          (D := 7 / 10) (q := 894 / 1000 * θ ^ 8 * (1 + 2 * a ^ 2)) (by norm_num) (by positivity)
          (Or.inr ⟨rfl, hp, by rw [← hadef]; nlinarith⟩) ?_
        rw [← hadef]
        set y := a ^ 2 with hy
        have hy0 : 0 ≤ y := sq_nonneg _
        have e1 : (a + b i) ^ 2 ≤ 4 * y := by rw [hy]; nlinarith
        have e2 : 1 - y - b i ^ 2 + (a + b i) ^ 2 ≤ (1 + 2 * y) ^ 3 * (1 - y - b i ^ 2) := by
          have e3 : 1 - 2 * y ≤ 1 - y - b i ^ 2 := by linarith
          have e4 : 4 * y ≤ ((1 + 2 * y) ^ 3 - 1) * (1 - 2 * y) := by
            have : ((1 + 2 * y) ^ 3 - 1) * (1 - 2 * y) - 4 * y
                = 2 * y * (1 - 8 * y ^ 2 - 8 * y ^ 3) := by
              ring
            have h2 : y ^ 2 ≤ (1 / 9) ^ 2 := pow_le_pow_left₀ hy0 ha2 2
            have h3 : y ^ 3 ≤ (1 / 9) ^ 3 := pow_le_pow_left₀ hy0 ha2 3
            have h4 : 0 ≤ 1 - 8 * y ^ 2 - 8 * y ^ 3 := by linarith
            have := mul_nonneg (mul_nonneg two_pos.le hy0) h4
            linarith
          have e5 : 0 ≤ (1 + 2 * y) ^ 3 - 1 := by nlinarith [mul_nonneg hy0 hy0, pow_nonneg hy0 3]
          have e6 := mul_le_mul_of_nonneg_left e3 e5
          linarith
        have e7 : 1 ≤ 2 * (7 / 10) * (894 / 1000) ^ 3 * (θ ^ 24 * ((n : ℝ) + 2)) := by
          rw [hθ]; norm_num
        have e8 : 0 ≤ (1 + 2 * y) ^ 3 * (1 - y - b i ^ 2) := by
          refine mul_nonneg (by positivity) (by linarith)
        calc _ ≤ 1 * ((1 + 2 * y) ^ 3 * (1 - y - b i ^ 2)) := by rw [one_mul]; exact e2
          _ ≤ (2 * (7 / 10) * (894 / 1000) ^ 3 * (θ ^ 24 * ((n : ℝ) + 2)))
              * ((1 + 2 * y) ^ 3 * (1 - y - b i ^ 2)) := mul_le_mul_of_nonneg_right e7 e8
          _ = _ := by ring)
    rw [Real.sqrt_one, mul_one, eN] at h1
    have hinv : 1 / a ≤ 10 / 13 / θ ^ 7 := by
      rw [div_le_div_iff₀ ha t7]; linarith
    have hX : 2 * (7 / 10) * (894 / 1000 * θ ^ 8 * (1 + 2 * a ^ 2)) / a
        ≤ 9628 / 10000 * θ + 8345 / 10000 * θ ^ 8 := by
      have e : 2 * (7 / 10) * (894 / 1000 * θ ^ 8 * (1 + 2 * a ^ 2)) / a
          = 12516 / 10000 * θ ^ 8 * (1 / a) + 25032 / 10000 * θ ^ 8 * a := by field_simp; ring
      rw [e]
      have e1 : 12516 / 10000 * θ ^ 8 * (1 / a) ≤ 12516 / 10000 * θ ^ 8 * (10 / 13 / θ ^ 7) := by
        gcongr
      have e2 : 12516 / 10000 * θ ^ 8 * (10 / 13 / θ ^ 7) = 12516 / 13000 * θ := by
        field_simp; norm_num
      have e3 : 25032 / 10000 * θ ^ 8 * a ≤ 25032 / 10000 * θ ^ 8 * (1 / 3) := by gcongr
      have e4 : 0 < θ ^ 8 := by positivity
      rw [e2] at e1
      linarith
    have hZ : θ ^ 12 * (4 / a + 4) ≤ 40 / 13 * θ ^ 5 + 4 * θ ^ 12 := by
      have e1 : θ ^ 12 * (4 / a) = 4 * θ ^ 12 * (1 / a) := by ring
      have e2 : 4 * θ ^ 12 * (1 / a) ≤ 4 * θ ^ 12 * (10 / 13 / θ ^ 7) := by gcongr
      have e3 : 4 * θ ^ 12 * (10 / 13 / θ ^ 7) = 40 / 13 * θ ^ 5 := by field_simp; norm_num
      linarith
    linarith
  · -- the largest magnitude is above 1/3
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
    have hFsum : ∑ i ∈ F, part b i ≤ 2 * θ ^ 8 := by
      refine (sum_le_card_nsmul F _ _ fun i _ => hdir i).trans ?_
      rw [nsmul_eq_mul]
      have : (#F : ℝ) ≤ 1 := by exact_mod_cast hFcard
      exact mul_le_of_le_one_left (by positivity) this
    have hsub : ∑ i ∈ (univ.erase p).filter (fun i => ¬ D / 2 < b i ^ 2), b i ^ 2 ≤ D := by
      rw [← hrest]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg (b i)
    have h1 := sum_part_le hb ((univ.erase p).filter fun i => ¬ D / 2 < b i ^ 2)
      (X := 2 * 1 * (126 / 100 * θ ^ 8 / s) / a) (Y := Y) (D := D)
      (by positivity) hY0 hsub (fun i hi => by
        rw [mem_filter, not_lt] at hi
        have hbi := hb.1 i
        refine part_le_insertion_sharp hb hnorm (Ne.symm (ne_of_mem_erase hi.1)) (hp i)
          (D := 1) (q := 126 / 100 * θ ^ 8 / s) (by norm_num) (by positivity) (Or.inl rfl) ?_
        rw [← hadef, ← hD]
        have hS0 : D / 2 ≤ D - b i ^ 2 := by linarith [hi.2]
        have e1 : (a + b i) ^ 2 ≤ 3 / 2 := by nlinarith [sq_nonneg (a - 2 * b i), hi.2]
        have e2 : D - b i ^ 2 + (a + b i) ^ 2 ≤ 4 / D * (D - b i ^ 2) := by
          have e3 : 3 / 2 ≤ 3 / D * (D - b i ^ 2) := by
            calc (3 : ℝ) / 2 = 3 / D * (D / 2) := by field_simp
              _ ≤ _ := by gcongr
          have e4 : D - b i ^ 2 ≤ 1 / D * (D - b i ^ 2) := by
            refine le_mul_of_one_le_left (by linarith) ?_
            rw [le_div_iff₀ hpos]; linarith
          have e5 : 4 / D * (D - b i ^ 2) = 3 / D * (D - b i ^ 2) + 1 / D * (D - b i ^ 2) := by ring
          linarith
        have e6 : 4 / D ≤ 4 / s ^ 3 := by
          have : s ^ 3 ≤ D := by rw [← hs2]; nlinarith [sq_nonneg s]
          gcongr
        have e7 : 2 * 1 * (126 / 100 * θ ^ 8 / s) ^ 3 * ((D - b i ^ 2) * ((n : ℝ) + 2))
            = 2 * (126 / 100) ^ 3 / s ^ 3 * (D - b i ^ 2) * (θ ^ 24 * ((n : ℝ) + 2)) := by ring
        rw [e7, hθ, mul_one]
        have e8 : 4 / s ^ 3 ≤ 2 * (126 / 100) ^ 3 / s ^ 3 := by gcongr; norm_num
        have e9 : 0 ≤ D - b i ^ 2 := by linarith
        exact e2.trans (mul_le_mul_of_nonneg_right (e6.trans e8) e9))
    rw [eN] at h1
    have hX : 2 * 1 * (126 / 100 * θ ^ 8 / s) / a * √D ≤ 189 / 25 * θ ^ 8 := by
      rw [← hs]
      have e : 2 * 1 * (126 / 100 * θ ^ 8 / s) / a * s = 252 / 100 * θ ^ 8 / a := by
        field_simp; norm_num
      rw [e, div_le_iff₀ ha]
      have : 0 < θ ^ 8 := by positivity
      nlinarith
    have hZ : θ ^ 12 * (4 / a + 4) ≤ 16 * θ ^ 12 := by
      have h12 : 4 / a ≤ 12 := by rw [div_le_iff₀ ha]; linarith
      have : 0 < θ ^ 12 := by positivity
      nlinarith
    have hsplit := sum_filter_add_sum_filter_not (univ.erase p) (fun i => D / 2 < b i ^ 2)
      (fun i => part b i)
    rw [← hF] at hsplit
    rw [← hsplit]
    linarith

end Comparison

end Shepp
