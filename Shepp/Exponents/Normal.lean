import Shepp.Exponents.Analytic

/-!
# Normal approximation

If `∑ c j ^ 2 = 1` and all `c j ≤ β ≤ 0.45`, then the density of `∑ c j * u j` differs from the density
of the centred normal law with variance `1 / 3` by at most `0.14 * β ^ 2`, and the probabilities of
symmetric intervals differ by at most `0.09 * β ^ 2`. We compare the characteristic functions
`chf c t = ∏ sinc (t * c j)` and `exp (-t ^ 2 / 6)`.
-/

open MeasureTheory Finset

namespace Shepp

variable {m N : ℕ}

/-- The density of the centred normal law with variance `1 / 3`. -/
noncomputable def gauss (x : ℝ) : ℝ := √(3 / (2 * Real.pi)) * Real.exp (-3 * x ^ 2 / 2)

namespace Normal

open Real Filter Topology Analytic

/-! ### Comparison near `0` -/

/-- Taylor sums for `sin` and `exp`; the remaining polynomial has positive Bernstein coefficients. -/
theorem sinc_fine {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ π) :
    1 - (y ^ 4 / 180 + y ^ 6 / 2835 + y ^ 8 / 78000) ≤ exp (y ^ 2 / 6) * sinc y := by
  rcases hy0.eq_or_lt with rfl | hpos
  · simp
  have hs0 := (DensityBound.sinc_bounds (x := y) (by rwa [abs_of_pos hpos])).1
  have h1 := Real.sum_lt_sin_of_pos hpos (n := 6) (by decide) (by norm_num)
  have h2 := Real.sum_le_exp_of_nonneg (x := y ^ 2 / 6) (by positivity) 6
  have hz : y ^ 2 ≤ 99 / 10 := by nlinarith [Real.pi_lt_d4]
  have h3 : 1 - y ^ 2 / 6 + (y ^ 2) ^ 2 / 120 - (y ^ 2) ^ 3 / 5040 + (y ^ 2) ^ 4 / 362880
      - (y ^ 2) ^ 5 / 39916800 ≤ sinc y := by
    rw [sinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]
    refine le_trans (le_of_eq ?_) h1.le
    norm_num [sum_range_succ, Nat.factorial]
    ring
  have h4 : 1 + y ^ 2 / 6 + (y ^ 2) ^ 2 / 72 + (y ^ 2) ^ 3 / 1296 + (y ^ 2) ^ 4 / 31104
      + (y ^ 2) ^ 5 / 933120 ≤ exp (y ^ 2 / 6) := by
    refine le_trans (le_of_eq ?_) h2
    norm_num [sum_range_succ, Nat.factorial]
    ring
  rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, show y ^ 6 = (y ^ 2) ^ 3 by ring,
    show y ^ 8 = (y ^ 2) ^ 4 by ring]
  have hz0 : 0 ≤ y ^ 2 := sq_nonneg y
  generalize y ^ 2 = z at *
  have h5 := mul_le_mul_of_nonneg_right h4 hs0
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + z / 6 + z ^ 2 / 72 + z ^ 3 / 1296
    + z ^ 4 / 31104 + z ^ 5 / 933120 by positivity)
  have hw : 0 ≤ 99 / 10 - z := sub_nonneg.2 hz
  have h7 : 0 ≤ z ^ 4 * (13250 / 6939650181234771 * (99 / 10 - z) ^ 6
      + 9500 / 991378597319253 * z * (99 / 10 - z) ^ 5
      + 112300 / 6939650181234771 * z ^ 2 * (99 / 10 - z) ^ 4
      + 427565 / 37011467633252112 * z ^ 3 * (99 / 10 - z) ^ 3
      + 1213063 / 369153339510878208 * z ^ 4 * (99 / 10 - z) ^ 2
      + 7189957 / 17765504463961013760 * z ^ 5 * (99 / 10 - z)
      + 7672120073 / 56849614284675244032000 * z ^ 6) := by positivity
  have h8 : (1 + z / 6 + z ^ 2 / 72 + z ^ 3 / 1296 + z ^ 4 / 31104 + z ^ 5 / 933120)
      * (1 - z / 6 + z ^ 2 / 120 - z ^ 3 / 5040 + z ^ 4 / 362880 - z ^ 5 / 39916800)
      - (1 - (z ^ 2 / 180 + z ^ 3 / 2835 + z ^ 4 / 78000))
      = z ^ 4 * (13250 / 6939650181234771 * (99 / 10 - z) ^ 6
      + 9500 / 991378597319253 * z * (99 / 10 - z) ^ 5
      + 112300 / 6939650181234771 * z ^ 2 * (99 / 10 - z) ^ 4
      + 427565 / 37011467633252112 * z ^ 3 * (99 / 10 - z) ^ 3
      + 1213063 / 369153339510878208 * z ^ 4 * (99 / 10 - z) ^ 2
      + 7189957 / 17765504463961013760 * z ^ 5 * (99 / 10 - z)
      + 7672120073 / 56849614284675244032000 * z ^ 6) := by ring
  linarith

theorem one_sub_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h2 : ∏ i ∈ s, (1 - f i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => sub_nonneg.2 (h1 i)) fun i _ => by linarith [h0 i]
    nlinarith [h0 a]

/-- The polynomial in the bound near `0`. -/
noncomputable def Q (t : ℝ) : ℝ :=
  t ^ 4 / 180 + 81 / 400 / 2835 * t ^ 6 + (81 / 400) ^ 2 / 78000 * t ^ 8

theorem near {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β t : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ0 : 0 < β) (hβ' : β ≤ 0.45) (ht0 : 0 ≤ t) (ht : t * β ≤ π) :
    |chf c t - exp (-(t ^ 2 / 6))| ≤ β ^ 2 * (exp (-(t ^ 2 / 6)) * Q t) := by
  have hg := chf_gauss hc hβ hsum ht0 ht
  rw [abs_of_nonpos (by linarith [hg.2]), neg_sub]
  set e : Fin N → ℝ := fun j => 1 - exp ((t * c j) ^ 2 / 6) * sinc (t * c j) with he
  have harg : ∀ j, 0 ≤ t * c j ∧ t * c j ≤ π := fun j =>
    ⟨mul_nonneg ht0 (hc j).le, (mul_le_mul_of_nonneg_left (hβ j) ht0).trans ht⟩
  have hb : ∀ j, 0 ≤ sinc (t * c j) ∧ sinc (t * c j) ≤ exp (-((t * c j) ^ 2 / 6)) := fun j =>
    DensityBound.sinc_bounds (by rw [abs_of_nonneg (harg j).1]; exact (harg j).2)
  have he0 : ∀ j, 0 ≤ e j := by
    intro j
    have h1 := mul_le_mul_of_nonneg_left (hb j).2 (Real.exp_pos ((t * c j) ^ 2 / 6)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    exact sub_nonneg.2 h1
  have he1 : ∀ j, e j ≤ 1 := fun j =>
    sub_le_self _ (mul_nonneg (Real.exp_pos _).le (hb j).1)
  have hprod : chf c t = exp (-(t ^ 2 / 6)) * ∏ j, (1 - e j) := by
    have h1 : exp (-(t ^ 2 / 6)) = ∏ j, exp (-((t * c j) ^ 2 / 6)) := by
      rw [← Real.exp_sum]
      congr 1
      calc -(t ^ 2 / 6) = -(t ^ 2 / 6) * ∑ j, c j ^ 2 := by rw [hsum, mul_one]
        _ = _ := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [h1, ← prod_mul_distrib, chf]
    refine prod_congr rfl fun j _ => ?_
    simp only [he, sub_sub_cancel]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hβ2 : β ^ 2 ≤ 81 / 400 := by nlinarith
  have hei : ∀ j, e j ≤ β ^ 2 * Q t * c j ^ 2 := by
    intro j
    have h1 := sinc_fine (harg j).1 (harg j).2
    have hx0 : 0 ≤ c j ^ 2 := sq_nonneg _
    have hx : c j ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (hc j).le (hβ j) 2
    have hx' : c j ^ 2 ≤ 81 / 400 := hx.trans hβ2
    have hB : 0 ≤ β ^ 2 := sq_nonneg _
    have a2 : (c j ^ 2) ^ 2 ≤ β ^ 2 * c j ^ 2 := by nlinarith
    have a3 : (c j ^ 2) ^ 3 ≤ 81 / 400 * (β ^ 2 * c j ^ 2) := by
      calc (c j ^ 2) ^ 3 = c j ^ 2 * (c j ^ 2) ^ 2 := by ring
        _ ≤ _ := mul_le_mul hx' a2 (by positivity) (by norm_num)
    have a4 : (c j ^ 2) ^ 4 ≤ (81 / 400) ^ 2 * (β ^ 2 * c j ^ 2) := by
      calc (c j ^ 2) ^ 4 = c j ^ 2 * (c j ^ 2) ^ 3 := by ring
        _ ≤ 81 / 400 * (81 / 400 * (β ^ 2 * c j ^ 2)) :=
          mul_le_mul hx' a3 (by positivity) (by norm_num)
        _ = _ := by ring
    calc e j ≤ (t * c j) ^ 4 / 180 + (t * c j) ^ 6 / 2835 + (t * c j) ^ 8 / 78000 := by
          simp only [he]
          linarith
      _ = t ^ 4 / 180 * (c j ^ 2) ^ 2 + t ^ 6 / 2835 * (c j ^ 2) ^ 3
          + t ^ 8 / 78000 * (c j ^ 2) ^ 4 := by ring
      _ ≤ t ^ 4 / 180 * (β ^ 2 * c j ^ 2) + t ^ 6 / 2835 * (81 / 400 * (β ^ 2 * c j ^ 2))
          + t ^ 8 / 78000 * ((81 / 400) ^ 2 * (β ^ 2 * c j ^ 2)) := by gcongr
      _ = _ := by unfold Q; ring
  have h2 : ∑ j, e j ≤ β ^ 2 * Q t := by
    calc _ ≤ ∑ j, β ^ 2 * Q t * c j ^ 2 := sum_le_sum fun j _ => hei j
      _ = _ := by rw [← mul_sum, hsum, mul_one]
  have h3 := one_sub_sum_le univ e he0 he1
  rw [hprod]
  have h4 := mul_le_mul_of_nonneg_left (show 1 - ∏ j, (1 - e j) ≤ β ^ 2 * Q t by linarith)
    (Real.exp_pos (-(t ^ 2 / 6))).le
  linarith

/-! ### Comparison further out -/

theorem tail_num {p r : ℝ} (hp : 400 / 81 ≤ p) (hr : π ≤ r) :
    exp (-(p * log r)) * (p ^ 3 * r ^ 4) ≤ 41.3 := by
  have hπ := Real.pi_gt_d4
  have hr0 : 0 < r := by linarith
  have hl1 : 1 ≤ log π := by
    rw [Real.le_log_iff_exp_le Real.pi_pos]
    linarith [Real.exp_one_lt_d9]
  have hlr : log π ≤ log r := Real.log_le_log Real.pi_pos hr
  have h1 : p ^ 3 ≤ (400 / 81) ^ 3 * exp (p - 400 / 81) := by
    have h2 : p / (400 / 81) ≤ exp (p / (400 / 81) - 1) := by
      linarith [Real.add_one_le_exp (p / (400 / 81) - 1)]
    have h3 := pow_le_pow_left₀ (by positivity) h2 3
    rw [← Real.exp_natCast_mul] at h3
    have h4 : exp ((3 : ℕ) * (p / (400 / 81) - 1)) ≤ exp (p - 400 / 81) :=
      Real.exp_le_exp.2 (by push_cast; linarith)
    calc p ^ 3 = (400 / 81) ^ 3 * (p / (400 / 81)) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h4) (by norm_num)
  have h2 : r ^ 4 = exp (4 * log r) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_natCast_mul, Real.exp_log hr0]
  have h3 : exp (-(p * log r)) * exp (4 * log r) * exp (p - 400 / 81) ≤ exp (-(15 / 16 * log π)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hl1),
      mul_nonneg (show 0 ≤ p - 4 by linarith) (sub_nonneg.2 hlr)]
  have h4 : 2.92 ≤ exp (15 / 16 * log π) := by
    refine le_of_pow_le_pow_left₀ (n := 16) (by norm_num) (Real.exp_pos _).le ?_
    have e : exp (15 / 16 * log π) ^ 16 = π ^ 15 := by
      rw [← Real.exp_natCast_mul, show ((16 : ℕ) : ℝ) * (15 / 16 * log π) = (15 : ℕ) * log π by
        push_cast; ring, Real.exp_natCast_mul, Real.exp_log Real.pi_pos]
    rw [e]
    calc (2.92 : ℝ) ^ 16 ≤ 3.1415 ^ 15 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hπ.le _
  have h5 : exp (-(15 / 16 * log π)) ≤ 1 / 2.92 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  calc exp (-(p * log r)) * (p ^ 3 * r ^ 4)
      ≤ exp (-(p * log r)) * ((400 / 81) ^ 3 * exp (p - 400 / 81) * r ^ 4) := by gcongr
    _ = (400 / 81) ^ 3 * (exp (-(p * log r)) * exp (4 * log r) * exp (p - 400 / 81)) := by
        rw [h2]; ring
    _ ≤ (400 / 81) ^ 3 * (1 / 2.92) := mul_le_mul_of_nonneg_left (h3.trans h5) (by norm_num)
    _ ≤ _ := by norm_num

theorem far {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β t : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ0 : 0 < β) (hβ' : β ≤ 0.45) (ht : π < t * β) : 6.98 < t ∧
    |chf c t - exp (-(t ^ 2 / 6))| ≤ β ^ 2 * (exp (-(t ^ 2 / 6)) * Q t + 41.3 / t ^ 4) := by
  have hπ := Real.pi_gt_d4
  have ht0 : 0 < t := by
    by_contra h
    nlinarith
  have ht7 : 6.98 < t := by
    norm_num at hβ' ⊢
    nlinarith
  refine ⟨ht7, ?_⟩
  have h1 := chf_tail hc hβ0 hβ hsum ht.le
  have hβ2 : β ^ 2 ≤ 81 / 400 := by nlinarith
  have hp : 400 / 81 ≤ 1 / β ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 := tail_num hp ht.le
  have e1 : (1 / β ^ 2) ^ 3 * (t * β) ^ 4 = t ^ 4 / β ^ 2 := by field_simp
  rw [e1, ← le_div_iff₀ (by positivity)] at h2
  have e2 : 41.3 / (t ^ 4 / β ^ 2) = β ^ 2 * (41.3 / t ^ 4) := by field_simp
  rw [e2] at h2
  have hQ : 1 ≤ β ^ 2 * Q t := by
    have hX : 9 ≤ β ^ 2 * t ^ 2 := by nlinarith
    have hY : 48 ≤ t ^ 2 := by norm_num at ht7; nlinarith
    have hY2 : 48 ^ 2 ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hY 2
    have h3 : 1 / 9 ≤ t ^ 2 / 180 + 81 / 400 / 2835 * (t ^ 2) ^ 2 := by linarith
    have h4 := mul_le_mul hX h3 (by norm_num) (by positivity)
    have h5 : 0 ≤ β ^ 2 * ((81 / 400) ^ 2 / 78000 * t ^ 8) := by positivity
    unfold Q
    linarith
  have hg := Real.exp_pos (-(t ^ 2 / 6))
  have h3 := mul_le_mul_of_nonneg_left hQ hg.le
  have h4 := abs_sub (chf c t) (exp (-(t ^ 2 / 6)))
  rw [abs_of_pos hg] at h4
  linarith

/-! ### The integrals of the bound -/

/-- The bound divided by `β ^ 2` (for `j = 4`, `n = 3`), and by `β ^ 2 * r` (for `j = 3`, `n = 4`). -/
noncomputable def G (j n : ℕ) (r : ℝ) : ℝ :=
  (1 / 180 * (r ^ j * exp (-(1 / 6) * r ^ 2))
    + 81 / 400 / 2835 * (r ^ (j + 2) * exp (-(1 / 6) * r ^ 2))
    + (81 / 400) ^ 2 / 78000 * (r ^ (j + 4) * exp (-(1 / 6) * r ^ 2)))
  + (Set.Ioi 6.98).indicator (fun r => 41.3 / r ^ (n + 1)) r

theorem G_nonneg (j n : ℕ) {r : ℝ} (_hr : 0 ≤ r) : 0 ≤ G j n r := by
  have h0 := Real.exp_pos (-(1 / 6) * r ^ 2)
  have : 0 ≤ (Set.Ioi 6.98).indicator (fun r : ℝ => 41.3 / r ^ (n + 1)) r :=
    Set.indicator_apply_nonneg fun _ => by positivity
  unfold G
  positivity

theorem G_eq_mul (r : ℝ) : G 4 3 r = r * G 3 4 r := by
  unfold G
  by_cases h : r ∈ Set.Ioi (6.98 : ℝ)
  · have h0 : 0 < r := lt_trans (by norm_num) (Set.mem_Ioi.1 h)
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    field_simp
    ring
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    ring

theorem bound {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ0 : 0 < β) (hβ' : β ≤ 0.45) (t : ℝ) :
    |chf c t - exp (-(1 / 6) * t ^ 2)| ≤ β ^ 2 * G 4 3 |t| := by
  have ht := abs_nonneg t
  rw [← chf_abs, ← sq_abs t, show -(1 / 6) * |t| ^ 2 = -(|t| ^ 2 / 6) by ring]
  generalize |t| = r at *
  have e : G 4 3 r = exp (-(r ^ 2 / 6)) * Q r
      + (Set.Ioi 6.98).indicator (fun r => 41.3 / r ^ 4) r := by
    unfold G Q
    rw [show -(1 / 6) * r ^ 2 = -(r ^ 2 / 6) by ring]
    ring
  rw [e]
  rcases le_or_gt (r * β) π with h | h
  · refine (near hc hsum hβ hβ0 hβ' ht h).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg β))
    exact le_add_of_nonneg_right (Set.indicator_apply_nonneg fun _ => by positivity)
  · obtain ⟨h1, h2⟩ := far hc hsum hβ hβ0 hβ' h
    rwa [Set.indicator_of_mem (Set.mem_Ioi.2 h1)]

theorem mom_int (k : ℕ) : IntegrableOn (fun r : ℝ => r ^ k * exp (-(1 / 6) * r ^ 2)) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 6) (by norm_num) (s := k)
    (by linarith [k.cast_nonneg (α := ℝ)])
  simpa only [Real.rpow_natCast] using h

theorem mom_eq (k : ℕ) : ∫ r in Set.Ioi (0 : ℝ), r ^ k * exp (-(1 / 6) * r ^ 2)
    = (1 / 6 : ℝ) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := k) (b := 1 / 6) two_pos
    (by linarith [k.cast_nonneg (α := ℝ)]) (by norm_num)
  simpa only [Real.rpow_natCast, Real.rpow_two] using h

theorem mom_succ (k : ℕ) : ∫ r in Set.Ioi (0 : ℝ), r ^ (k + 2) * exp (-(1 / 6) * r ^ 2)
    = 3 * (k + 1) * ∫ r in Set.Ioi (0 : ℝ), r ^ k * exp (-(1 / 6) * r ^ 2) := by
  have hk : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
  rw [mom_eq, mom_eq]
  push_cast
  rw [show ((k : ℝ) + 2 + 1) / 2 = ((k : ℝ) + 1) / 2 + 1 by ring, Real.Gamma_add_one hk.ne',
    show -((k : ℝ) + 2 + 1) / 2 = -((k : ℝ) + 1) / 2 + (-1) by ring,
    Real.rpow_add (by norm_num), Real.rpow_neg_one]
  ring

theorem mom_zero : ∫ r in Set.Ioi (0 : ℝ), r ^ 0 * exp (-(1 / 6) * r ^ 2) ≤ 2.171 := by
  simp only [pow_zero, one_mul]
  rw [integral_gaussian_Ioi]
  have h3 : √(π / (1 / 6)) ≤ 4.342 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_d4]
  linarith

theorem mom_one : ∫ r in Set.Ioi (0 : ℝ), r ^ 1 * exp (-(1 / 6) * r ^ 2) = 3 := by
  rw [mom_eq]
  norm_num [Real.rpow_neg_one]

theorem tail_int {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun r : ℝ => 41.3 / r ^ (n + 1)) (Set.Ioi 6.98) ∧
    ∫ r in Set.Ioi (6.98 : ℝ), 41.3 / r ^ (n + 1) = 41.3 / (n * 6.98 ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : Set.EqOn (fun r : ℝ => 41.3 * r ^ (-((n + 1 : ℕ) : ℝ))) (fun r : ℝ => 41.3 / r ^ (n + 1))
      (Set.Ioi 6.98) := by
    intro r hr
    have hr0 : 0 < r := lt_trans (by norm_num) (Set.mem_Ioi.1 hr)
    simp only
    rw [Real.rpow_neg hr0.le, Real.rpow_natCast, div_eq_mul_inv]
  have hlt : -((n + 1 : ℕ) : ℝ) < -1 := by push_cast; linarith
  have hi : IntegrableOn (fun r : ℝ => 41.3 * r ^ (-((n + 1 : ℕ) : ℝ))) (Set.Ioi 6.98) :=
    (integrableOn_Ioi_rpow_of_lt hlt (by norm_num)).const_mul 41.3
  refine ⟨hi.congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_Ioi_rpow_of_lt hlt (by norm_num),
    show -((n + 1 : ℕ) : ℝ) + 1 = -(n : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  field_simp

theorem G_int (j : ℕ) {n : ℕ} (hn : 0 < n) : IntegrableOn (G j n) (Set.Ioi 0) ∧
    ∫ r in Set.Ioi (0 : ℝ), G j n r = (1 / 180 + 81 / 400 / 2835 * (3 * (j + 1))
      + (81 / 400) ^ 2 / 78000 * (9 * (j + 1) * (j + 3)))
        * (∫ r in Set.Ioi (0 : ℝ), r ^ j * exp (-(1 / 6) * r ^ 2)) + 41.3 / (n * 6.98 ^ n) := by
  have i0 := (mom_int j).const_mul (1 / 180)
  have i2 := (mom_int (j + 2)).const_mul (81 / 400 / 2835)
  have i4 := (mom_int (j + 4)).const_mul ((81 / 400) ^ 2 / 78000)
  have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioi 6.98 = Set.Ioi 6.98 := by
    rw [Set.Ioi_inter_Ioi, sup_of_le_right (by norm_num)]
  have it : IntegrableOn ((Set.Ioi 6.98).indicator fun r : ℝ => 41.3 / r ^ (n + 1)) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 (tail_int hn).1).integrableOn
  have i02 : IntegrableOn (fun r : ℝ => 1 / 180 * (r ^ j * exp (-(1 / 6) * r ^ 2))
    + 81 / 400 / 2835 * (r ^ (j + 2) * exp (-(1 / 6) * r ^ 2))) (Set.Ioi 0) := i0.add i2
  have i024 : IntegrableOn (fun r : ℝ => 1 / 180 * (r ^ j * exp (-(1 / 6) * r ^ 2))
    + 81 / 400 / 2835 * (r ^ (j + 2) * exp (-(1 / 6) * r ^ 2))
    + (81 / 400) ^ 2 / 78000 * (r ^ (j + 4) * exp (-(1 / 6) * r ^ 2))) (Set.Ioi 0) := i02.add i4
  refine ⟨i024.add it, ?_⟩
  unfold G
  rw [integral_add i024 it, integral_add i02 i4, integral_add i0 i2, integral_const_mul,
    integral_const_mul, integral_const_mul, setIntegral_indicator measurableSet_Ioi, hsub,
    (tail_int hn).2, mom_succ (j + 2), mom_succ j]
  push_cast
  ring

theorem G_abs_int (j : ℕ) {n : ℕ} (hn : 0 < n) : Integrable fun t : ℝ => G j n |t| := by
  have h := (G_int j hn).1
  have h1 : IntegrableOn (fun t : ℝ => G j n |t|) (Set.Ioi 0) :=
    h.congr_fun (fun t ht => by rw [abs_of_pos (Set.mem_Ioi.1 ht)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ => G j n |t|) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h1
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

theorem G_dens : ∫ t : ℝ, G 4 3 |t| ≤ 0.14 * (2 * π) := by
  have hπ := Real.pi_gt_d4
  rw [integral_comp_abs (f := G 4 3), (G_int 4 (by norm_num)).2, mom_succ 2, mom_succ 0]
  have h0 := mom_zero
  generalize ∫ r in Set.Ioi (0 : ℝ), r ^ 0 * exp (-(1 / 6) * r ^ 2) = M at *
  norm_num at h0 ⊢
  linarith

theorem G_prob : ∫ t : ℝ, G 3 4 |t| ≤ 0.09 * π := by
  have hπ := Real.pi_gt_d4
  rw [integral_comp_abs (f := G 3 4), (G_int 3 (by norm_num)).2, mom_succ 1, mom_one]
  norm_num
  linarith

/-! ### Fourier inversion -/

theorem gauss_inversion (x : ℝ) :
    gauss x = (2 * π)⁻¹ * ∫ t, cos (t * x) * exp (-(1 / 6) * t ^ 2) := by
  have hπ := Real.pi_pos
  have h := congrArg Complex.re (fourierIntegral_gaussian (b := ((1 / 6 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; norm_num) x)
  have hb : ∀ t : ℝ, Complex.exp (Complex.I * x * t) * Complex.exp (-((1 / 6 : ℝ) : ℂ) * (t : ℂ) ^ 2)
      = Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) * ((exp (-(1 / 6) * t ^ 2) : ℝ) : ℂ) := by
    intro t
    push_cast
    congr 2
    ring
  simp only [hb] at h
  have e1 : ((π : ℂ) / ((1 / 6 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
      * Complex.exp (-(x : ℂ) ^ 2 / (4 * ((1 / 6 : ℝ) : ℂ)))
      = ((√(6 * π) * exp (-3 * x ^ 2 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 2
    · ring
    · ring
  rw [e1, Complex.ofReal_re, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm] at h
  · simp only [Complex.reCLM_apply, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re] at h
    rw [h, gauss, ← mul_assoc]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (by positivity)]
    nth_rewrite 1 [← Real.sqrt_sq (show 0 ≤ 2 * π by positivity)]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  · refine (integrable_exp_neg_mul_sq (b := 1 / 6) (by norm_num)).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]

theorem continuous_gauss : Continuous gauss := by
  unfold gauss
  fun_prop

theorem sub_inversion (hm : 1 ≤ m) {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j)
    (hint : Integrable (chf c)) (x : ℝ) : dens c x - gauss x
      = (2 * π)⁻¹ * ∫ t, cos (t * x) * (chf c t - exp (-(1 / 6) * t ^ 2)) := by
  have hb : ∀ {f : ℝ → ℝ}, Integrable f → Continuous f → Integrable fun t => cos (t * x) * f t := by
    intro f hf hfc
    refine hf.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  rw [dens_inversion hm hc hint, gauss_inversion, ← mul_sub, ← integral_sub (hb hint (continuous_chf c))
    (hb (integrable_exp_neg_mul_sq (by norm_num)) (by fun_prop))]
  simp only [mul_sub]

theorem abs_integral_cos_le (r t : ℝ) (ht : r ≠ 0) : |∫ x in (-t)..t, cos (r * x)| ≤ 2 / |r| := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) ht, integral_cos, smul_eq_mul, abs_mul,
    abs_inv, ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg r)
  have h1 := Real.abs_sin_le_one (r * t)
  have h2 := Real.abs_sin_le_one (r * -t)
  have h3 := abs_sub (sin (r * t)) (sin (r * -t))
  linarith

end Normal

open Shepp.Normal Shepp.Analytic

/-- What the hypotheses of the two theorems give. -/
theorem normal_aux {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ' : β ≤ 0.45) : 1 ≤ m ∧ 0 < β ∧ Integrable (chf c) := by
  norm_num at hβ'
  refine ⟨?_, (hc 0).trans_le (hβ 0), integrable_chf hc (fun j => (hβ j).trans (by linarith)) hsum⟩
  by_contra hm
  obtain rfl : m = 0 := by omega
  rw [Fin.sum_univ_one] at hsum
  nlinarith [hc 0, hβ 0]

/-- The density is close to that of the normal law with the same variance. -/
theorem dens_sub_normal {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ' : β ≤ 0.45) (x : ℝ) : |dens c x - gauss x| ≤ 0.14 * β ^ 2 := by
  obtain ⟨hm, hβ0, hint⟩ := normal_aux hc hsum hβ hβ'
  have h2π : 0 < 2 * Real.pi := by positivity
  have hπ := Real.pi_pos
  rw [sub_inversion hm hc hint, abs_mul, abs_of_pos (inv_pos.2 h2π), inv_mul_le_iff₀ h2π]
  have h : |∫ t, Real.cos (t * x) * (chf c t - Real.exp (-(1 / 6) * t ^ 2))|
      ≤ ∫ t : ℝ, β ^ 2 * G 4 3 |t| := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((G_abs_int 4 (n := 3) (by norm_num)).const_mul _)
      (ae_of_all _ fun t => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
      (bound hc hsum hβ hβ0 hβ' t)
  rw [integral_const_mul] at h
  have := mul_le_mul_of_nonneg_left G_dens (sq_nonneg β)
  linarith

/-- The probability of a symmetric interval is close to that for the normal law. -/
theorem prob_sub_normal {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ' : β ≤ 0.45) {t : ℝ} (ht : 0 ≤ t) :
    |(cube (m + 1)).real {u | |lin c u| < t} - ∫ x in (-t)..t, gauss x| ≤ 0.09 * β ^ 2 := by
  obtain ⟨hm, hβ0, hint⟩ := normal_aux hc hsum hβ hβ'
  have h2π : 0 < 2 * Real.pi := by positivity
  have hπ := Real.pi_pos
  have h1 : (cube (m + 1)).real {u | |lin c u| < t} = ∫ x in (-t)..t, dens c x := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      ← prob_eq_integral_dens hc measurableSet_Ioo]
    simp only [abs_lt, Set.mem_Ioo]
  set D : ℝ → ℝ := fun r => chf c r - Real.exp (-(1 / 6) * r ^ 2) with hD
  have hDc : Continuous D := by
    have := continuous_chf c
    fun_prop
  have hDi : Integrable D := hint.sub (integrable_exp_neg_mul_sq (by norm_num))
  rw [h1, ← intervalIntegral.integral_sub (integrable_dens hc).intervalIntegrable
    (continuous_gauss.intervalIntegrable _ _)]
  have h2 : ∀ x, dens c x - gauss x = (2 * Real.pi)⁻¹ * ∫ r, Real.cos (r * x) * D r :=
    sub_inversion hm hc hint
  simp only [h2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_integral_swap
    (f := fun x r => Real.cos (r * x) * D r), abs_mul,
    abs_of_pos (inv_pos.2 h2π), inv_mul_le_iff₀ h2π]
  · have h3 : |∫ r, ∫ x in (-t)..t, Real.cos (r * x) * D r| ≤ ∫ r : ℝ, 2 * β ^ 2 * G 3 4 |r| := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((G_abs_int 3 (n := 4) (by norm_num)).const_mul _)
        (ae_of_all _ fun r => ?_)
      rw [intervalIntegral.integral_mul_const, Real.norm_eq_abs, abs_mul]
      have hb := bound hc hsum hβ hβ0 hβ' r
      rw [G_eq_mul |r|] at hb
      have hG := G_nonneg 3 4 (abs_nonneg r)
      rcases eq_or_ne r 0 with rfl | hr
      · have h0 : D 0 = 0 := by
          rw [abs_zero, zero_mul, mul_zero] at hb
          exact abs_nonpos_iff.1 hb
        rw [h0, abs_zero, mul_zero]
        exact mul_nonneg (by positivity) (G_nonneg 3 4 le_rfl)
      · calc _ ≤ 2 / |r| * (β ^ 2 * (|r| * G 3 4 |r|)) :=
              mul_le_mul (abs_integral_cos_le r t hr) hb (abs_nonneg _) (by positivity)
          _ = _ := by
              have := abs_pos.2 hr
              field_simp
    rw [integral_const_mul] at h3
    have := mul_le_mul_of_nonneg_left G_prob (sq_nonneg β)
    linarith
  · have : IsFiniteMeasure (volume.restrict (Set.uIoc (-t) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Set.uIoc]; exact measure_Ioc_lt_top⟩
    refine (hDi.norm.comp_snd _).mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun p => ?_)
    · unfold Function.uncurry
      fun_prop
    · rw [Function.uncurry, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

end Shepp
