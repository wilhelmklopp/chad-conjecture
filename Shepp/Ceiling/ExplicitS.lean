import Shepp.Ceiling.ExplicitSmallS
import Shepp.Small.DegreeFive

/-! # The harmonic ceiling with an explicit constant below 100 -/

open MeasureTheory Finset

namespace Shepp

variable {n m N : ℕ}

theorem exceed_le_half (b : Fin N → ℝ) : exceed b ≤ 1 / 2 := by
  rw [← Comparison.avgSign_const (m := N) (1 / 2)]
  refine Comparison.avgSign_mono fun e => ?_
  set c := |lin b fun j => sg (e j)| with hc
  have hc0 : 0 ≤ c := abs_nonneg _
  have h1 := SmallEntries.real_lt_neg b c
  have hm1 : MeasurableSet {u : Fin N → ℝ | c < lin b u} :=
    measurableSet_lt measurable_const (SmallEntries.measurable_lin _)
  have hdisj : Disjoint {u : Fin N → ℝ | lin b u < -c} {u | c < lin b u} := by
    refine Set.disjoint_left.2 fun u h2 h3 => ?_
    have h2' : lin b u < -c := h2
    have h3' : c < lin b u := h3
    linarith
  have h4 := measureReal_union (μ := cube N) hdisj hm1
  have h5 : (cube N).real ({u : Fin N → ℝ | lin b u < -c} ∪ {u | c < lin b u}) ≤ 1 :=
    measureReal_le_one
  linarith

/-- One more kick, with the error `G`. -/
theorem meanPass_step (hm : 1 ≤ m) (b : Fin (m + 1) → ℝ) (hb : Generic b) {A G : ℝ}
    (hprev : ∀ i, 2 * meanPass (others b i) ≤ A + 2 * exceed (others b i))
    (hG : Fd b ≤ Fc b + G) :
    2 * meanPass b ≤ A + 1 / ((m : ℝ) + 1) + 2 * exceed b + G / ((m : ℝ) + 1) := by
  have h1 := meanPass_succ hm b hb
  have h3 := Fc_eq hm hb
  have h4 := key_inequality hm hb.1
  have h5 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) => hprev i
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    at h5
  push_cast at h5
  set P := meanPass b
  set Q := ∑ i, meanPass (others b i)
  set E := ∑ i, exceed (others b i)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (m : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hk] at h1 h3 h5 ⊢
  have hk2 : 0 < k := by rw [hk]; positivity
  have hP : 2 * P * k = 2 * Q + Fd b := by
    rw [h1]; field_simp
  have hmain : 2 * P * k ≤ (A + 1 / k + 2 * exceed b + G / k) * k := by
    have e : (A + 1 / k + 2 * exceed b + G / k) * k = k * A + 1 + 2 * (k * exceed b) + G := by
      field_simp
    rw [e, hP]
    linarith
  exact le_of_mul_le_mul_right hmain hk2

/-- The induction started at `K + 1` kicks, where the exact bound is known. -/
theorem meanPass_le_from {g : ℕ → ℝ} (K : ℕ)
    (hbase : ∀ b : Fin (K + 1) → ℝ, Generic b →
      2 * meanPass b ≤ ∑ s ∈ range (K + 1), 1 / ((s : ℝ) + 1) - 1)
    (hg : ∀ (m : ℕ) (b : Fin (m + 1) → ℝ), K < m → Generic b → Fd b ≤ Fc b + g m) (j : ℕ) :
    ∀ b : Fin (K + j + 1) → ℝ, Generic b →
      2 * meanPass b ≤ ∑ s ∈ range (K + j + 1), 1 / ((s : ℝ) + 1) - 1 + 2 * exceed b
        + ∑ s ∈ range j, g (K + s + 1) / (((K + s : ℕ) : ℝ) + 2) := by
  induction j with
  | zero =>
    intro b hb
    have h1 := hbase b hb
    have h2 := exceed_nonneg b
    simp only [range_zero, sum_empty, add_zero]
    linarith
  | succ j ih =>
    intro b hb
    refine (meanPass_step (m := K + j + 1) (by omega) b hb
      (A := ∑ s ∈ range (K + j + 1), 1 / ((s : ℝ) + 1) - 1
        + ∑ s ∈ range j, g (K + s + 1) / (((K + s : ℕ) : ℝ) + 2)) (G := g (K + j + 1))
      (fun i => (ih (others b i) (generic_others hb i)).trans (le_of_eq (by ring)))
      (hg (K + j + 1) b (by omega) hb)).trans (le_of_eq ?_)
    have eS : ∑ s ∈ range (K + (j + 1) + 1), 1 / ((s : ℝ) + 1)
        = ∑ s ∈ range (K + j + 1), 1 / ((s : ℝ) + 1) + 1 / (((K + j + 1 : ℕ) : ℝ) + 1) :=
      sum_range_succ _ (K + j + 1)
    rw [eS, sum_range_succ _ j]
    have ek : ((K + j + 1 : ℕ) : ℝ) + 1 = ((K + j : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [ek]
    generalize exceed b = X
    ring

namespace Comparison

theorem theta_facts' {m : ℕ} (hm : 512 ≤ m) :
    0 < (m : ℝ) ^ (-(1 / 24) : ℝ) ∧ (m : ℝ) ^ (-(1 / 24) : ℝ) ≤ 7712 / 10000 ∧
      ((m : ℝ) ^ (-(1 / 24) : ℝ)) ^ 24 * m = 1 ∧
      ((m : ℝ) ^ (-(1 / 24) : ℝ)) ^ 5 = (m : ℝ) ^ (-(5 / 24) : ℝ) ∧
      ((m : ℝ) ^ (-(1 / 24) : ℝ)) ^ 7 = (m : ℝ) ^ (-(7 / 24) : ℝ) := by
  have hmR : (512 : ℝ) ≤ m := by exact_mod_cast hm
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
    have h1 : θ ^ 24 * 512 ≤ 1 := by rw [← h24]; gcongr
    have h2 : (1 : ℝ) / 512 ≤ (7712 / 10000) ^ 24 := by norm_num
    linarith
  · rw [hpow 5]; congr 1
  · rw [hpow 7]; congr 1

/-- The error for `16 ≤ m < 512`, in terms of `m + 1`. -/
noncomputable def errMid (x : ℝ) : ℝ :=
  1588 / 1000 * x ^ (1 / 6 : ℝ) + 2858 / 1000 * x ^ (-(1 / 3) : ℝ)

/-- The error for `m ≥ 512`. -/
noncomputable def errTail (x : ℝ) : ℝ :=
  x ^ (-(1 / 24) : ℝ) + 31 / 10 * x ^ (-(5 / 24) : ℝ) + 6 * x ^ (-(7 / 24) : ℝ)

/-- The error in the step from `m` to `m + 1` kicks. -/
noncomputable def errS (m : ℕ) : ℝ :=
  if m < 16 then √((m : ℝ) + 1) else if m < 512 then errMid ((m : ℝ) + 1) else errTail m

theorem norm_bound_sharp (hm : 16 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) : Fd b - Fc b ≤ errS m := by
  unfold errS
  rw [ite_eq_right (by omega)]
  split_ifs with h
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [e]
    set x := (n : ℝ) + 2 with hx
    have hx0 : 0 < x := by positivity
    set s := x ^ (-(1 / 3) : ℝ) with hs
    have hs0 : 0 < s := Real.rpow_pos_of_pos hx0 _
    have hs3 : s ^ 3 * x = 1 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
      rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ hx0.ne'
    have h1 := direct_case hb hnorm (t := 794 / 1000 * s) (s := s) (by positivity) (by
        have e2 : 2 * (794 / 1000 * s) ^ 3 * x = 2 * (794 / 1000) ^ 3 * (s ^ 3 * x) := by ring
        rw [← hx, e2, hs3]; norm_num) hs0 (by rw [← hx, hs3])
    rw [← hx] at h1
    have h2 : s * √x = x ^ (1 / 6 : ℝ) := by
      rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
      norm_num
    unfold errMid
    rw [← hs, ← h2]
    linarith
  · have hm5 : 512 ≤ m := not_lt.1 h
    obtain ⟨h0, h1, h24, h5, h7⟩ := theta_facts' hm5
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 + 1 := ⟨m - 2, by omega⟩
    unfold errTail
    rw [← h5, ← h7, sub_eq_sum_part]
    set θ := ((n + 1 + 1 : ℕ) : ℝ) ^ (-(1 / 24) : ℝ)
    have h24' := h24
    push_cast at h24'
    have hθ : θ ^ 24 * ((n : ℝ) + 2) = 1 := by linarith
    have hθ' : θ ^ 24 * (((n + 1 : ℕ) : ℝ) + 1) = 1 := by push_cast; linarith
    obtain ⟨p, -, hp⟩ := exists_max_image (univ : Finset (Fin (n + 1 + 1 + 1))) b ⟨0, mem_univ 0⟩
    rcases le_or_gt (13 / 10 * θ ^ 7) (b p) with h' | h'
    · exact large_case_sharp hm5 hb hnorm h0 h1 hθ (fun i => hp i (mem_univ i)) h'
    · exact small_case_sharp hm5 hb hnorm h0 h1 hθ' fun i => (hp i (mem_univ i)).trans h'.le

/-- The increments for integer times exceed those for uniform times by at most `errS m`. -/
theorem Fd_le_errS (m : ℕ) (b : Fin (m + 1) → ℝ) (hb : Generic b) : Fd b ≤ Fc b + errS m := by
  rcases lt_or_ge m 16 with h | h
  · unfold errS
    rw [ite_eq_left h]
    linarith [sub_le_sqrt hb]
  · have hs : 0 < ∑ j, b j ^ 2 := sum_pos (fun j _ => pow_pos (hb.1 j) 2) univ_nonempty
    have hc : 0 < (√(∑ j, b j ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hs)
    have := norm_bound_sharp h (generic_smul hc hb) (by
      simp only [mul_pow]
      rw [← mul_sum, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne'])
    rw [sub_smul hc] at this
    linarith

/-- An antiderivative for the sums of the errors. -/
noncomputable def potMid (x : ℝ) : ℝ :=
  9528 / 1000 * x ^ (1 / 6 : ℝ) - 8574 / 1000 * x ^ (-(1 / 3) : ℝ)

theorem errMid_div_le {x : ℝ} (hx : 1 ≤ x) :
    errMid (x + 1) / (x + 1) ≤ potMid (x + 1) - potMid x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have h1 := rpow_div_le (s := 1 / 3) (by norm_num) (by norm_num) hx
  have h2 : (x + 1) ^ (-(1 / 3) : ℝ) ≤ x ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)
  have h3 : (x + 1) ^ (-(1 / 3) : ℝ) / (x + 1) ≤ x ^ (-(1 / 3) : ℝ) / (x + 1) :=
    div_le_div_of_nonneg_right h2 hx1.le
  have h := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / (x + 1))) (p := 1 / 6)
    (by rw [neg_le_neg_iff, div_le_one hx1]; linarith) (by norm_num) (by norm_num)
  have e : 1 + -(1 / (x + 1)) = x / (x + 1) := by field_simp; ring
  rw [e, Real.div_rpow hx0.le hx1.le, div_le_iff₀ (Real.rpow_pos_of_pos hx1 _)] at h
  have h4 : (x + 1) ^ (1 / 6 : ℝ) / (x + 1) ≤ 6 * ((x + 1) ^ (1 / 6 : ℝ) - x ^ (1 / 6 : ℝ)) := by
    have e2 : (1 + 1 / 6 * -(1 / (x + 1))) * (x + 1) ^ (1 / 6 : ℝ)
        = (x + 1) ^ (1 / 6 : ℝ) - 1 / 6 * ((x + 1) ^ (1 / 6 : ℝ) / (x + 1)) := by ring
    rw [e2] at h
    linarith
  unfold errMid potMid
  have e3 : (1588 / 1000 * (x + 1) ^ (1 / 6 : ℝ) + 2858 / 1000 * (x + 1) ^ (-(1 / 3) : ℝ)) / (x + 1)
      = 1588 / 1000 * ((x + 1) ^ (1 / 6 : ℝ) / (x + 1))
        + 2858 / 1000 * ((x + 1) ^ (-(1 / 3) : ℝ) / (x + 1)) := by ring
  rw [e3]
  linarith

theorem sqrt_div_le {x : ℝ} (hx : 0 ≤ x) : √(x + 1) / (x + 1) ≤ 2 * √(x + 1) - 2 * √x := by
  have hx1 : 0 < x + 1 := by linarith
  set a := √x with ha
  set c := √(x + 1) with hc
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx
  have hc2 : c ^ 2 = x + 1 := Real.sq_sqrt hx1.le
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hc0 : 0 < c := Real.sqrt_pos.2 hx1
  have hac : a ≤ c := Real.sqrt_le_sqrt (by linarith)
  rw [← hc2, div_le_iff₀ (by positivity)]
  have h1 : (c - a) * (c + a) = 1 := by nlinarith
  have h2 : 1 ≤ (c - a) * (2 * c) := by nlinarith
  nlinarith

/-- An antiderivative for the sums of the errors for `m ≥ 512`. -/
noncomputable def potTail (x : ℝ) : ℝ :=
  -(24 * x ^ (-(1 / 24) : ℝ) + 372 / 25 * x ^ (-(5 / 24) : ℝ) + 144 / 7 * x ^ (-(7 / 24) : ℝ))

theorem errTail_div_le {x : ℝ} (hx : 1 ≤ x) :
    errTail x / (x + 1) ≤ potTail (x + 1) - potTail x := by
  have h1 := rpow_div_le (s := 1 / 24) (by norm_num) (by norm_num) hx
  have h2 := rpow_div_le (s := 5 / 24) (by norm_num) (by norm_num) hx
  have h3 := rpow_div_le (s := 7 / 24) (by norm_num) (by norm_num) hx
  unfold errTail potTail
  have e : (x ^ (-(1 / 24) : ℝ) + 31 / 10 * x ^ (-(5 / 24) : ℝ) + 6 * x ^ (-(7 / 24) : ℝ)) / (x + 1)
      = x ^ (-(1 / 24) : ℝ) / (x + 1) + 31 / 10 * (x ^ (-(5 / 24) : ℝ) / (x + 1))
        + 6 * (x ^ (-(7 / 24) : ℝ) / (x + 1)) := by ring
  rw [e]
  linarith

/-- The sum of the errors from `m = 6` on, by telescoping. -/
theorem sum_errS_le (j : ℕ) :
    ∑ s ∈ range j, errS (5 + s + 1) / (((5 + s : ℕ) : ℝ) + 2)
      ≤ if 5 + j ≤ 15 then 2 * √((5 + j : ℕ) + 1 : ℝ) - 2 * √6
        else if 5 + j ≤ 511 then 8 - 2 * √6 + potMid (((5 + j : ℕ) : ℝ) + 1) - potMid 16
        else 8 - 2 * √6 + (potMid 512 - potMid 16)
          + (potTail (((5 + j : ℕ) : ℝ) + 1) - potTail 512) := by
  have h16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [sum_range_succ]
    have e0 : ((5 + (j + 1) : ℕ) : ℝ) + 1 = (((5 + j : ℕ) : ℝ) + 1) + 1 := by push_cast; ring
    have e1 : ((5 + j : ℕ) : ℝ) + 2 = (((5 + j : ℕ) : ℝ) + 1) + 1 := by ring
    have e2 : ((5 + j + 1 : ℕ) : ℝ) = ((5 + j : ℕ) : ℝ) + 1 := by push_cast; ring
    have hy1 : (1 : ℝ) ≤ ((5 + j : ℕ) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ ((5 + j : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    rw [e0, e1]
    rcases lt_or_ge (5 + j) 15 with c1 | c1
    · rw [ite_eq_left (by omega)] at ih
      have hE : errS (5 + j + 1) = √(((5 + j : ℕ) : ℝ) + 1 + 1) := by
        unfold errS; rw [ite_eq_left (by omega), e2]
      rw [hE, ite_eq_left (by omega)]
      have := sqrt_div_le (x := ((5 + j : ℕ) : ℝ) + 1) (by linarith)
      linarith
    rcases lt_or_ge (5 + j) 511 with c2 | c2
    · have hE : errS (5 + j + 1) = errMid (((5 + j : ℕ) : ℝ) + 1 + 1) := by
        unfold errS; rw [ite_eq_right (by omega), ite_eq_left (by omega), e2]
      rw [hE, ite_eq_right (by omega), ite_eq_left (by omega)]
      have h3 := errMid_div_le hy1
      rcases Nat.eq_or_lt_of_le c1 with c3 | c3
      · rw [ite_eq_left (by omega)] at ih
        have e4 : ((5 + j : ℕ) : ℝ) + 1 = 16 := by rw [← c3]; norm_num
        rw [e4] at ih h3 ⊢
        rw [h16] at ih
        linarith
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at ih
        linarith
    · have hE : errS (5 + j + 1) = errTail (((5 + j : ℕ) : ℝ) + 1) := by
        unfold errS; rw [ite_eq_right (by omega), ite_eq_right (by omega), e2]
      rw [hE, ite_eq_right (by omega), ite_eq_right (by omega)]
      have h3 := errTail_div_le hy1
      rcases Nat.eq_or_lt_of_le c2 with c3 | c3
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at ih
        have e4 : ((5 + j : ℕ) : ℝ) + 1 = 512 := by rw [← c3]; norm_num
        rw [e4] at ih h3 ⊢
        linarith
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at ih
        linarith

theorem potTail_nonpos {x : ℝ} (hx : 0 < x) : potTail x ≤ 0 := by
  unfold potTail
  have h1 := Real.rpow_pos_of_pos hx (-(1 / 24))
  have h2 := Real.rpow_pos_of_pos hx (-(5 / 24))
  have h3 := Real.rpow_pos_of_pos hx (-(7 / 24))
  linarith

theorem rpow_pow_eq {x : ℝ} (hx : 0 < x) {a c : ℝ} (k : ℕ) (h : a * k = c) :
    (x ^ a) ^ k = x ^ c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, h]

theorem sum_errS_le_const (j : ℕ) :
    ∑ s ∈ range j, errS (5 + s + 1) / (((5 + s : ℕ) : ℝ) + 2) ≤ 87 / 2 := by
  refine (sum_errS_le j).trans ?_
  have h6 : 48 / 10 ≤ 2 * √(6 : ℝ) := by
    have : (24 / 10 : ℝ) ≤ √6 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  -- values at 16 and at 512
  have a16 : (1587 / 1000 : ℝ) ≤ (16 : ℝ) ^ (1 / 6 : ℝ) := by
    refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (6 : ℕ) ≠ 0)).1 ?_
    rw [rpow_pow_eq (by norm_num) 6 (show (1 / 6 : ℝ) * (6 : ℕ) = 1 by norm_num), Real.rpow_one]
    norm_num
  have b16 : (16 : ℝ) ^ (-(1 / 3) : ℝ) ≤ 397 / 1000 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [rpow_pow_eq (by norm_num) 3 (show (-(1 / 3) : ℝ) * (3 : ℕ) = -1 by norm_num),
      Real.rpow_neg_one]
    norm_num
  have mono : ∀ x : ℝ, 0 < x → x ≤ 512 → potMid x ≤ potMid 512 := by
    intro x hx0 hx
    unfold potMid
    have h1 : x ^ (1 / 6 : ℝ) ≤ (512 : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow hx0.le hx (by norm_num)
    have h2 : (512 : ℝ) ^ (-(1 / 3) : ℝ) ≤ x ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hx0 hx (by norm_num)
    linarith
  have a512 : (512 : ℝ) ^ (1 / 6 : ℝ) ≤ 28285 / 10000 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (6 : ℕ) ≠ 0)).1 ?_
    rw [rpow_pow_eq (by norm_num) 6 (show (1 / 6 : ℝ) * (6 : ℕ) = 1 by norm_num), Real.rpow_one]
    norm_num
  have b512 : (1 / 8 : ℝ) ≤ (512 : ℝ) ^ (-(1 / 3) : ℝ) := by
    refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [rpow_pow_eq (by norm_num) 3 (show (-(1 / 3) : ℝ) * (3 : ℕ) = -1 by norm_num),
      Real.rpow_neg_one]
    norm_num
  have hmid : potMid 512 - potMid 16 ≤ 1417 / 100 := by
    unfold potMid; linarith
  obtain ⟨c0, c1, -, c5, c7⟩ := theta_facts' (le_refl 512)
  have ec : ((512 : ℕ) : ℝ) = 512 := by norm_num
  rw [ec] at c0 c1 c5 c7
  have htail : -potTail 512 ≤ 2592 / 100 := by
    unfold potTail
    rw [← c5, ← c7]
    have d5 := pow_le_pow_left₀ c0.le c1 5
    have d7 := pow_le_pow_left₀ c0.le c1 7
    norm_num at d5 d7
    linarith
  split_ifs with g1 g2
  · have h1 : ((5 + j : ℕ) : ℝ) + 1 ≤ 4 ^ 2 := by
      have : ((5 + j : ℕ) : ℝ) ≤ 15 := by exact_mod_cast g1
      linarith
    have h2 : √(((5 + j : ℕ) : ℝ) + 1) ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, h1⟩
    linarith
  · have h1 : ((5 + j : ℕ) : ℝ) + 1 ≤ 512 := by
      have : ((5 + j : ℕ) : ℝ) ≤ 511 := by exact_mod_cast g2
      linarith
    have := mono _ (by positivity) h1
    linarith
  · have h1 := potTail_nonpos (x := ((5 + j : ℕ) : ℝ) + 1) (by positivity)
    linarith

end Comparison

/-- **Random kicks, with an explicit constant.** For generic magnitudes in random order with random
signs the mean number of passages is at most `(1/2) (1/2 + … + 1/(n+1)) + 89/4`. -/
theorem meanPass_le_explicit (b : Fin (n + 1) → ℝ) (hb : Generic b) :
    meanPass b ≤ (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) / 2 + 89 / 4 := by
  rcases le_or_gt n 5 with h | h
  · linarith [meanPass_le_half_harmonic_five h b hb]
  · obtain ⟨j, rfl⟩ : ∃ j, n = 5 + j := ⟨n - 5, by omega⟩
    have h1 := meanPass_le_from 5 (fun b hb => by
      linarith [meanPass_le_half_harmonic_five (le_refl 5) b hb])
      (fun m b _ hb => Comparison.Fd_le_errS m b hb) j b hb
    have h2 := exceed_le_half b
    have h3 := Comparison.sum_errS_le_const j
    linarith

/-- **The harmonic ceiling with an explicit constant.** For every symmetric law without atoms and
every `n`, `E N_n ≤ 2 (1/2 + 1/3 + … + 1/(n+1)) + 89`. -/
theorem expectedZeros_le_harmonic_add_89 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hatom : ∀ x, μ {x} = 0) (hsymm : μ.map (fun x => -x) = μ) (n : ℕ) :
    expectedZeros μ n ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) + 89 := by
  have : NullSingletonClass μ := ⟨hatom⟩
  have h := expectedZeros_le (n := n) μ hsymm fun b hb => meanPass_le_explicit b hb
  linarith

end Shepp

