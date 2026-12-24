import Shepp.Exponents.Exact

/-!
# Sharper constants

The normal approximation of `Normal.lean` for magnitudes up to one half of the norm, density constants
for magnitudes up to `0.55` and `0.6` of the norm, and better bounds for the mean of `|∑ c j * u j|` if
one magnitude is at least half the norm.
-/

open MeasureTheory Finset

namespace Shepp

variable {m N : ℕ}

namespace Sharper

open Real Filter Topology Analytic Shepp.Normal

/-! ### Comparison near `0` and further out -/

/-- The polynomial in the bound near `0`, for magnitudes with squares at most `B`. -/
noncomputable def Q (B t : ℝ) : ℝ := t ^ 4 / 180 + B / 2835 * t ^ 6 + B ^ 2 / 78000 * t ^ 8

theorem near {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β t B : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ2 : β ^ 2 ≤ B) (ht0 : 0 ≤ t) (ht : t * β ≤ π) :
    |chf c t - exp (-(t ^ 2 / 6))| ≤ β ^ 2 * (exp (-(t ^ 2 / 6)) * Q B t) := by
  have hB0 : 0 ≤ B := (sq_nonneg β).trans hβ2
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
  have hei : ∀ j, e j ≤ β ^ 2 * Q B t * c j ^ 2 := by
    intro j
    have h1 := sinc_fine (harg j).1 (harg j).2
    have hx0 : 0 ≤ c j ^ 2 := sq_nonneg _
    have hx : c j ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (hc j).le (hβ j) 2
    have hx' : c j ^ 2 ≤ B := hx.trans hβ2
    have a2 : (c j ^ 2) ^ 2 ≤ β ^ 2 * c j ^ 2 := by nlinarith
    have a3 : (c j ^ 2) ^ 3 ≤ B * (β ^ 2 * c j ^ 2) := by
      calc (c j ^ 2) ^ 3 = c j ^ 2 * (c j ^ 2) ^ 2 := by ring
        _ ≤ _ := mul_le_mul hx' a2 (by positivity) hB0
    have a4 : (c j ^ 2) ^ 4 ≤ B ^ 2 * (β ^ 2 * c j ^ 2) := by
      calc (c j ^ 2) ^ 4 = c j ^ 2 * (c j ^ 2) ^ 3 := by ring
        _ ≤ B * (B * (β ^ 2 * c j ^ 2)) := mul_le_mul hx' a3 (by positivity) hB0
        _ = _ := by ring
    calc e j ≤ (t * c j) ^ 4 / 180 + (t * c j) ^ 6 / 2835 + (t * c j) ^ 8 / 78000 := by
          simp only [he]
          linarith
      _ = t ^ 4 / 180 * (c j ^ 2) ^ 2 + t ^ 6 / 2835 * (c j ^ 2) ^ 3
          + t ^ 8 / 78000 * (c j ^ 2) ^ 4 := by ring
      _ ≤ t ^ 4 / 180 * (β ^ 2 * c j ^ 2) + t ^ 6 / 2835 * (B * (β ^ 2 * c j ^ 2))
          + t ^ 8 / 78000 * (B ^ 2 * (β ^ 2 * c j ^ 2)) := by gcongr
      _ = _ := by unfold Q; ring
  have h2 : ∑ j, e j ≤ β ^ 2 * Q B t := by
    calc _ ≤ ∑ j, β ^ 2 * Q B t * c j ^ 2 := sum_le_sum fun j _ => hei j
      _ = _ := by rw [← mul_sum, hsum, mul_one]
  have h3 := one_sub_sum_le univ e he0 he1
  rw [hprod]
  have h4 := mul_le_mul_of_nonneg_left (show 1 - ∏ j, (1 - e j) ≤ β ^ 2 * Q B t by linarith)
    (Real.exp_pos (-(t ^ 2 / 6))).le
  linarith

theorem tail_num {p₀ p r : ℝ} (h0 : 4 ≤ p₀) (hp : p₀ ≤ p) (hr : π ≤ r) :
    exp (-(p * log r)) * (p ^ 3 * r ^ 4) ≤ p₀ ^ 3 * exp (-((p₀ - 4) * log π)) := by
  have hπ := Real.pi_gt_d4
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p₀ := by linarith
  have hl1 : 1 ≤ log π := by
    rw [Real.le_log_iff_exp_le Real.pi_pos]
    linarith [Real.exp_one_lt_d9]
  have hlr : log π ≤ log r := Real.log_le_log Real.pi_pos hr
  have h1 : p ^ 3 ≤ p₀ ^ 3 * exp (p - p₀) := by
    have h2 : p / p₀ ≤ exp (p / p₀ - 1) := by linarith [Real.add_one_le_exp (p / p₀ - 1)]
    have h3 := pow_le_pow_left₀ (div_nonneg (hp0.le.trans hp) hp0.le) h2 3
    rw [← Real.exp_natCast_mul] at h3
    have h4 : exp ((3 : ℕ) * (p / p₀ - 1)) ≤ exp (p - p₀) := by
      refine Real.exp_le_exp.2 ?_
      have e : p - p₀ = p₀ * (p / p₀ - 1) := by field_simp
      have : 0 ≤ p / p₀ - 1 := sub_nonneg.2 ((one_le_div hp0).2 hp)
      rw [e]
      push_cast
      nlinarith
    calc p ^ 3 = p₀ ^ 3 * (p / p₀) ^ 3 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
  have h2 : r ^ 4 = exp (4 * log r) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_natCast_mul, Real.exp_log hr0]
  have h3 : exp (-(p * log r)) * exp (4 * log r) * exp (p - p₀) ≤ exp (-((p₀ - 4) * log π)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hl1),
      mul_nonneg (show 0 ≤ p - 4 by linarith) (sub_nonneg.2 hlr)]
  calc exp (-(p * log r)) * (p ^ 3 * r ^ 4)
      ≤ exp (-(p * log r)) * (p₀ ^ 3 * exp (p - p₀) * r ^ 4) := by gcongr
    _ = p₀ ^ 3 * (exp (-(p * log r)) * exp (4 * log r) * exp (p - p₀)) := by
        rw [h2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The characteristic function beyond `π / β`. -/
theorem chf_far {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β t p₀ K : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ0 : 0 < β) (h0 : 4 ≤ p₀) (hβ2 : β ^ 2 * p₀ ≤ 1)
    (hK : p₀ ^ 3 * exp (-((p₀ - 4) * log π)) ≤ K) (ht : π < t * β) :
    0 < t ∧ |chf c t| ≤ β ^ 2 * (K / t ^ 4) := by
  have hπ := Real.pi_pos
  have ht0 : 0 < t := by
    by_contra h
    nlinarith
  refine ⟨ht0, (chf_tail hc hβ0 hβ hsum ht.le).trans ?_⟩
  have hp : p₀ ≤ 1 / β ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 := (tail_num h0 hp ht.le).trans hK
  have e1 : (1 / β ^ 2) ^ 3 * (t * β) ^ 4 = t ^ 4 / β ^ 2 := by field_simp
  rw [e1, ← le_div_iff₀ (by positivity)] at h2
  have e2 : K / (t ^ 4 / β ^ 2) = β ^ 2 * (K / t ^ 4) := by field_simp
  rwa [e2] at h2

/-! ### The integrals of the bound -/

/-- The bound divided by `β ^ 2` (for `j = 4`, `n = 3`), and by `β ^ 2 * r` (for `j = 3`, `n = 4`). -/
noncomputable def G (B K T : ℝ) (j n : ℕ) (r : ℝ) : ℝ :=
  (1 / 180 * (r ^ j * exp (-(1 / 6) * r ^ 2))
    + B / 2835 * (r ^ (j + 2) * exp (-(1 / 6) * r ^ 2))
    + B ^ 2 / 78000 * (r ^ (j + 4) * exp (-(1 / 6) * r ^ 2)))
  + (Set.Ioi T).indicator (fun r => K / r ^ (n + 1)) r

theorem G_nonneg {B K T : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (j n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ G B K T j n r := by
  have h0 := Real.exp_pos (-(1 / 6) * r ^ 2)
  have : 0 ≤ (Set.Ioi T).indicator (fun r : ℝ => K / r ^ (n + 1)) r :=
    Set.indicator_apply_nonneg fun _ => by positivity
  unfold G
  positivity

theorem G_eq_mul {B K T : ℝ} (hT : 0 < T) (r : ℝ) : G B K T 4 3 r = r * G B K T 3 4 r := by
  unfold G
  by_cases h : r ∈ Set.Ioi T
  · have h0 : 0 < r := lt_trans hT (Set.mem_Ioi.1 h)
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    field_simp
    ring
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    ring

theorem G_eq (B K T r : ℝ) : G B K T 4 3 r = exp (-(r ^ 2 / 6)) * Q B r
    + (Set.Ioi T).indicator (fun r => K / r ^ 4) r := by
  unfold G Q
  rw [show -(1 / 6) * r ^ 2 = -(r ^ 2 / 6) by ring]
  ring

theorem bound {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β B p₀ K T : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ0 : 0 < β) (h0 : 4 ≤ p₀) (hβ2 : β ^ 2 * p₀ ≤ 1) (hB : B * p₀ = 1)
    (hK : p₀ ^ 3 * exp (-((p₀ - 4) * log π)) ≤ K) (hT : T ^ 2 ≤ 9.86 * p₀)
    (t : ℝ) : |chf c t - exp (-(1 / 6) * t ^ 2)| ≤ β ^ 2 * G B K T 4 3 |t| := by
  have hp0 : 0 < p₀ := by linarith
  have hβB : β ^ 2 ≤ B := le_of_mul_le_mul_right (hβ2.trans hB.ge) hp0
  have hB0 : 0 ≤ B := (sq_nonneg β).trans hβB
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have ht := abs_nonneg t
  rw [← chf_abs, ← sq_abs t, show -(1 / 6) * |t| ^ 2 = -(|t| ^ 2 / 6) by ring, G_eq]
  generalize |t| = r at *
  rcases le_or_gt (r * β) π with h | h
  · refine (near hc hsum hβ hβB ht h).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg β))
    exact le_add_of_nonneg_right (Set.indicator_apply_nonneg fun _ => by positivity)
  · obtain ⟨hr0, h2⟩ := chf_far hc hsum hβ hβ0 h0 hβ2 hK h
    have hπ := Real.pi_gt_d4
    have hX : 9.86 ≤ β ^ 2 * r ^ 2 := by
      have := mul_self_le_mul_self Real.pi_pos.le h.le
      norm_num at hπ ⊢
      nlinarith
    have hY : 9.86 * p₀ ≤ r ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right hX hp0.le
      have h4 := mul_le_mul_of_nonneg_right hβ2 (sq_nonneg r)
      linarith
    have hTr : T ≤ r := le_of_sq_le_sq (hT.trans hY) hr0.le
    have hTr' : T < r := by
      refine lt_of_le_of_ne hTr fun h => ?_
      have := mul_self_lt_mul_self Real.pi_pos.le ‹π < r * β›
      have h5 : 9.86 < β ^ 2 * r ^ 2 := by
        norm_num at hπ ⊢
        nlinarith
      have h3 := mul_lt_mul_of_pos_right h5 hp0
      have h4 := mul_le_mul_of_nonneg_right hβ2 (sq_nonneg r)
      rw [h] at hT
      linarith
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 hTr')]
    have hQ : 1 ≤ β ^ 2 * Q B r := by
      have hY' : 39 ≤ r ^ 2 := by norm_num at hY; linarith
      have h4 := mul_le_mul hX hY' (by norm_num) (by positivity)
      have h5 : 0 ≤ β ^ 2 * (B / 2835 * r ^ 6 + B ^ 2 / 78000 * r ^ 8) := by positivity
      unfold Q
      norm_num at h4
      linarith
    have hg := Real.exp_pos (-(r ^ 2 / 6))
    have h3 := mul_le_mul_of_nonneg_left hQ hg.le
    have h4 := abs_sub (chf c r) (exp (-(r ^ 2 / 6)))
    rw [abs_of_pos hg] at h4
    linarith

theorem tail_int {T : ℝ} (hT : 0 < T) (K : ℝ) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun r : ℝ => K / r ^ (n + 1)) (Set.Ioi T) ∧
    ∫ r in Set.Ioi T, K / r ^ (n + 1) = K / (n * T ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : Set.EqOn (fun r : ℝ => K * r ^ (-((n + 1 : ℕ) : ℝ))) (fun r : ℝ => K / r ^ (n + 1))
      (Set.Ioi T) := by
    intro r hr
    have hr0 : 0 < r := lt_trans hT (Set.mem_Ioi.1 hr)
    simp only
    rw [Real.rpow_neg hr0.le, Real.rpow_natCast, div_eq_mul_inv]
  have hlt : -((n + 1 : ℕ) : ℝ) < -1 := by push_cast; linarith
  have hi : IntegrableOn (fun r : ℝ => K * r ^ (-((n + 1 : ℕ) : ℝ))) (Set.Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt hlt hT).const_mul K
  refine ⟨hi.congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_Ioi_rpow_of_lt hlt hT,
    show -((n + 1 : ℕ) : ℝ) + 1 = -(n : ℝ) by push_cast; ring, Real.rpow_neg hT.le,
    Real.rpow_natCast]
  field_simp

theorem G_int (B K : ℝ) {T : ℝ} (hT : 0 < T) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (G B K T j n) (Set.Ioi 0) ∧
    ∫ r in Set.Ioi (0 : ℝ), G B K T j n r = (1 / 180 + B / 2835 * (3 * (j + 1))
      + B ^ 2 / 78000 * (9 * (j + 1) * (j + 3)))
        * (∫ r in Set.Ioi (0 : ℝ), r ^ j * exp (-(1 / 6) * r ^ 2)) + K / (n * T ^ n) := by
  have i0 := (mom_int j).const_mul (1 / 180)
  have i2 := (mom_int (j + 2)).const_mul (B / 2835)
  have i4 := (mom_int (j + 4)).const_mul (B ^ 2 / 78000)
  have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioi T = Set.Ioi T := by
    rw [Set.Ioi_inter_Ioi, sup_of_le_right hT.le]
  have it : IntegrableOn ((Set.Ioi T).indicator fun r : ℝ => K / r ^ (n + 1)) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 (tail_int hT K hn).1).integrableOn
  have i02 : IntegrableOn (fun r : ℝ => 1 / 180 * (r ^ j * exp (-(1 / 6) * r ^ 2))
    + B / 2835 * (r ^ (j + 2) * exp (-(1 / 6) * r ^ 2))) (Set.Ioi 0) := i0.add i2
  have i024 : IntegrableOn (fun r : ℝ => 1 / 180 * (r ^ j * exp (-(1 / 6) * r ^ 2))
    + B / 2835 * (r ^ (j + 2) * exp (-(1 / 6) * r ^ 2))
    + B ^ 2 / 78000 * (r ^ (j + 4) * exp (-(1 / 6) * r ^ 2))) (Set.Ioi 0) := i02.add i4
  refine ⟨i024.add it, ?_⟩
  unfold G
  rw [integral_add i024 it, integral_add i02 i4, integral_add i0 i2, integral_const_mul,
    integral_const_mul, integral_const_mul, setIntegral_indicator measurableSet_Ioi, hsub,
    (tail_int hT K hn).2, mom_succ (j + 2), mom_succ j]
  push_cast
  ring

theorem abs_int {F : ℝ → ℝ} (h : IntegrableOn F (Set.Ioi 0)) : Integrable fun t : ℝ => F |t| := by
  have h1 : IntegrableOn (fun t : ℝ => F |t|) (Set.Ioi 0) :=
    h.congr_fun (fun t ht => by rw [abs_of_pos (Set.mem_Ioi.1 ht)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ => F |t|) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h1
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

/-! ### Magnitudes between `√(2 / 9)` and `1 / 2`: the error is also at most `9 / 2 * β ^ 2 * exp` -/

/-- What we gain beyond `5`. -/
noncomputable def gain (r : ℝ) : ℝ := (9 / 80 * r ^ 3 - 11 / 4 * r) * exp (-(1 / 6) * r ^ 2)

theorem gain_le {t : ℝ} (ht : 5 ≤ t) : 9 / 2 ≤ Q (1 / 4) t - (9 / 80 * t ^ 3 - 11 / 4 * t) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 5 := ⟨t - 5, by ring⟩
  have hs : 0 ≤ s := by linarith
  have h2 := sq_nonneg (s - 11 / 20)
  unfold Q
  nlinarith [mul_nonneg h2 hs, mul_nonneg h2 (pow_nonneg hs 2), mul_nonneg h2 (pow_nonneg hs 3),
    mul_nonneg h2 (pow_nonneg hs 4), mul_nonneg h2 (pow_nonneg hs 5), mul_nonneg h2 (pow_nonneg hs 6)]

theorem gain_int : IntegrableOn gain (Set.Ioi 5) ∧
    ∫ r in Set.Ioi (5 : ℝ), gain r = 177 / 80 * exp (-(25 / 6)) := by
  have hi : IntegrableOn gain (Set.Ioi 5) := by
    have h := ((mom_int 3).const_mul (9 / 80)).sub ((mom_int 1).const_mul (11 / 4))
    refine (IntegrableOn.mono_set h (Set.Ioi_subset_Ioi (by norm_num))).congr_fun
      (fun r _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    unfold gain
    ring
  refine ⟨hi, ?_⟩
  have hd : ∀ x ∈ Set.Ici (5 : ℝ), HasDerivAt
      (fun r : ℝ => -(27 / 80 * r ^ 2 - 249 / 40) * exp (-(1 / 6) * r ^ 2)) (gain x) x := by
    intro x _
    have h1 := (((hasDerivAt_pow 2 x).const_mul (27 / 80)).sub_const (249 / 40)).neg
    have h2 := ((hasDerivAt_pow 2 x).const_mul (-(1 / 6))).exp
    refine (h1.mul h2).congr_deriv ?_
    unfold gain
    simp only [Pi.neg_apply]
    push_cast
    ring
  have hl : Tendsto (fun r : ℝ => -(27 / 80 * r ^ 2 - 249 / 40) * exp (-(1 / 6) * r ^ 2)) atTop
      (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (-(81 / 40))
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (249 / 40)
    have h3 := h1.add h2
    rw [mul_zero, mul_zero, add_zero] at h3
    have h4 : Tendsto (fun r : ℝ => 1 / 6 * r ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
    refine (h3.comp h4).congr fun r => ?_
    simp only [Function.comp_apply]
    rw [show -(1 / 6 * r ^ 2) = -(1 / 6) * r ^ 2 by ring]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl]
  norm_num

/-- The bound for `2 / 9 ≤ β ^ 2`. -/
noncomputable def F (r : ℝ) : ℝ := G (1 / 4) 64 6.28 4 3 r - (Set.Ioi 5).indicator gain r

theorem F_int : IntegrableOn F (Set.Ioi 0) ∧ ∫ r in Set.Ioi (0 : ℝ), F r ≤ 0.15 * π := by
  obtain ⟨i1, e1⟩ := G_int (1 / 4) 64 (T := 6.28) (by norm_num) 4 (n := 3) (by norm_num)
  obtain ⟨i2, e2⟩ := gain_int
  have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioi 5 = Set.Ioi 5 := by
    rw [Set.Ioi_inter_Ioi, sup_of_le_right (by norm_num)]
  have i3 : IntegrableOn ((Set.Ioi 5).indicator gain) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 i2).integrableOn
  refine ⟨i1.sub i3, ?_⟩
  have hπ := Real.pi_gt_d4
  have h5 : exp (25 / 6) ≤ 67 := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num) ?_
    rw [← Real.exp_natCast_mul, show ((6 : ℕ) : ℝ) * (25 / 6) = (25 : ℕ) * 1 by norm_num,
      Real.exp_natCast_mul]
    calc exp 1 ^ 25 ≤ 2.7182818286 ^ 25 :=
          pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
      _ ≤ _ := by norm_num
  have h6 : 1 / 67 ≤ exp (-(25 / 6)) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) h5
  unfold F
  rw [integral_sub i1 i3, setIntegral_indicator measurableSet_Ioi, hsub, e1, e2, mom_succ 2, mom_succ 0]
  have h0 := mom_zero
  generalize ∫ r in Set.Ioi (0 : ℝ), r ^ 0 * exp (-(1 / 6) * r ^ 2) = M at *
  norm_num at h0 hπ ⊢
  linarith

theorem const_four : (4 : ℝ) ^ 3 * exp (-((4 - 4) * log π)) ≤ 64 := by norm_num

theorem bound_F {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ0 : 0 < β) (hβ1 : 2 / 9 ≤ β ^ 2) (hβ2 : β ^ 2 ≤ 1 / 4) (t : ℝ) :
    |chf c t - exp (-(1 / 6) * t ^ 2)| ≤ β ^ 2 * F |t| := by
  have hb := bound hc hsum hβ hβ0 le_rfl (by linarith) (B := 1 / 4) (by norm_num) const_four
    (T := 6.28) (by norm_num) t
  unfold F
  have ht := abs_nonneg t
  rcases le_or_gt |t| 5 with h5 | h5
  · rwa [Set.indicator_of_notMem (by simpa using h5), sub_zero]
  clear hb
  rw [Set.indicator_of_mem (Set.mem_Ioi.2 h5), G_eq, gain]
  rw [← chf_abs, ← sq_abs t, show -(1 / 6) * |t| ^ 2 = -(|t| ^ 2 / 6) by ring]
  generalize |t| = r at *
  have hg := Real.exp_pos (-(r ^ 2 / 6))
  have h1 : exp (-(r ^ 2 / 6)) ≤ β ^ 2 * (exp (-(r ^ 2 / 6)) *
      (Q (1 / 4) r - (9 / 80 * r ^ 3 - 11 / 4 * r))) := by
    have h2 := mul_le_mul hβ1 (gain_le h5.le) (by norm_num) (sq_nonneg β)
    have h3 := mul_le_mul_of_nonneg_left h2 hg.le
    linarith
  have hπ := Real.pi_gt_d4
  rcases le_or_gt (r * β) π with h | h
  · have h2 := chf_gauss hc hβ hsum ht h
    have h3 : 0 ≤ β ^ 2 * (Set.Ioi (6.28 : ℝ)).indicator (fun r => 64 / r ^ 4) r :=
      mul_nonneg (sq_nonneg β) (Set.indicator_apply_nonneg fun _ => by positivity)
    rw [abs_of_nonpos (by linarith [h2.2])]
    linarith [h2.1]
  · obtain ⟨hr0, h2⟩ := chf_far hc hsum hβ hβ0 le_rfl (by linarith) const_four h
    have hβh : β ≤ 1 / 2 := by nlinarith
    have h6 : 6.28 < r := by
      norm_num at hπ ⊢
      nlinarith
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 h6)]
    have h4 := abs_sub (chf c r) (exp (-(r ^ 2 / 6)))
    rw [abs_of_pos hg] at h4
    linarith

/-! ### Smaller magnitudes, and the integral for the probabilities -/

theorem const_nine : (9 / 2 : ℝ) ^ 3 * exp (-((9 / 2 - 4) * log π)) ≤ 51.5 := by
  have h1 : 1.77 ≤ exp ((9 / 2 - 4) * log π) := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Real.exp_pos _).le ?_
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * ((9 / 2 - 4) * log π) = log π by
      push_cast; ring, Real.exp_log Real.pi_pos]
    have := Real.pi_gt_d4
    norm_num at this ⊢
    linarith
  have h2 : exp (-((9 / 2 - 4) * log π)) ≤ 1 / 1.77 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (by norm_num)

theorem G_dens : ∫ r in Set.Ioi (0 : ℝ), G (2 / 9) 51.5 6.66 4 3 r ≤ 0.15 * π := by
  have hπ := Real.pi_gt_d4
  rw [(G_int (2 / 9) 51.5 (by norm_num) 4 (by norm_num)).2, mom_succ 2, mom_succ 0]
  have h0 := mom_zero
  generalize ∫ r in Set.Ioi (0 : ℝ), r ^ 0 * exp (-(1 / 6) * r ^ 2) = M at *
  norm_num at h0 hπ ⊢
  linarith

theorem G_prob : ∫ r in Set.Ioi (0 : ℝ), G (1 / 4) 64 6.28 3 4 r ≤ 0.05 * π := by
  have hπ := Real.pi_gt_d4
  rw [(G_int (1 / 4) 64 (by norm_num) 3 (by norm_num)).2, mom_succ 1, mom_one]
  norm_num at hπ ⊢
  linarith

theorem dens_of_bound (hm : 1 ≤ m) {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j)
    (hint : Integrable (chf c)) {E : ℝ → ℝ} {β C : ℝ} (hE : IntegrableOn E (Set.Ioi 0))
    (hEC : ∫ r in Set.Ioi (0 : ℝ), E r ≤ C * π)
    (hb : ∀ t, |chf c t - exp (-(1 / 6) * t ^ 2)| ≤ β ^ 2 * E |t|) (x : ℝ) :
    |dens c x - gauss x| ≤ C * β ^ 2 := by
  have h2π : 0 < 2 * π := by positivity
  rw [sub_inversion hm hc hint, abs_mul, abs_of_pos (inv_pos.2 h2π), inv_mul_le_iff₀ h2π]
  have h : |∫ t, Real.cos (t * x) * (chf c t - Real.exp (-(1 / 6) * t ^ 2))|
      ≤ ∫ t : ℝ, β ^ 2 * E |t| := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((abs_int hE).const_mul _) (ae_of_all _ fun t => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hb t)
  rw [integral_const_mul, integral_comp_abs (f := E)] at h
  have := mul_le_mul_of_nonneg_left hEC (sq_nonneg β)
  linarith

end Sharper

open Shepp.Normal Shepp.Analytic

/-- What the hypotheses of the two theorems give. -/
theorem normal_aux' {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ' : β ≤ 0.5) :
    1 ≤ m ∧ 0 < β ∧ β ^ 2 ≤ 1 / 4 ∧ Integrable (chf c) := by
  norm_num at hβ'
  have h0 : 0 < β := (hc 0).trans_le (hβ 0)
  refine ⟨?_, h0, by nlinarith, integrable_chf hc (fun j => (hβ j).trans (by linarith)) hsum⟩
  by_contra hm
  obtain rfl : m = 0 := by omega
  rw [Fin.sum_univ_one] at hsum
  nlinarith [hc 0, hβ 0]

/-- The density is close to that of the normal law with the same variance, for magnitudes up to `1/2`. -/
theorem dens_sub_normal' {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ' : β ≤ 0.5) (x : ℝ) : |dens c x - gauss x| ≤ 0.15 * β ^ 2 := by
  obtain ⟨hm, hβ0, hβ2, hint⟩ := normal_aux' hc hsum hβ hβ'
  rcases le_total (2 / 9) (β ^ 2) with h | h
  · exact Sharper.dens_of_bound hm hc hint Sharper.F_int.1 Sharper.F_int.2
      (Sharper.bound_F hc hsum hβ hβ0 h hβ2) x
  · exact Sharper.dens_of_bound hm hc hint
      (Sharper.G_int (2 / 9) 51.5 (T := 6.66) (by norm_num) 4 (n := 3) (by norm_num)).1 Sharper.G_dens
      (Sharper.bound hc hsum hβ hβ0 (p₀ := 9 / 2) (by norm_num) (by linarith) (by norm_num)
        Sharper.const_nine (by norm_num)) x

/-- The probability of a symmetric interval is close to that for the normal law, for magnitudes up to
`1/2`. -/
theorem prob_sub_normal' {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {β : ℝ}
    (hβ : ∀ j, c j ≤ β) (hβ' : β ≤ 0.5) {t : ℝ} (ht : 0 ≤ t) :
    |(cube (m + 1)).real {u | |lin c u| < t} - ∫ x in (-t)..t, gauss x| ≤ 0.10 * β ^ 2 := by
  obtain ⟨hm, hβ0, hβ2, hint⟩ := normal_aux' hc hsum hβ hβ'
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
  · have h3 : |∫ r, ∫ x in (-t)..t, Real.cos (r * x) * D r|
        ≤ ∫ r : ℝ, 2 * β ^ 2 * Sharper.G (1 / 4) 64 6.28 3 4 |r| := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((Sharper.abs_int (Sharper.G_int (1 / 4) 64 (by norm_num) 3
        (n := 4) (by norm_num)).1).const_mul _) (ae_of_all _ fun r => ?_)
      rw [intervalIntegral.integral_mul_const, Real.norm_eq_abs, abs_mul]
      have hb := Sharper.bound hc hsum hβ hβ0 le_rfl (by linarith) (B := 1 / 4) (by norm_num)
        Sharper.const_four (T := 6.28) (by norm_num) r
      rw [Sharper.G_eq_mul (by norm_num) |r|] at hb
      have hG := Sharper.G_nonneg (B := 1 / 4) (K := 64) (T := 6.28) (by norm_num) (by norm_num) 3 4
        (abs_nonneg r)
      rcases eq_or_ne r 0 with rfl | hr
      · have h0 : D 0 = 0 := by
          rw [abs_zero, zero_mul, mul_zero] at hb
          exact abs_nonpos_iff.1 hb
        rw [h0, abs_zero, mul_zero]
        rw [abs_zero] at hG
        exact mul_nonneg (by positivity) hG
      · calc _ ≤ 2 / |r| * (β ^ 2 * (|r| * Sharper.G (1 / 4) 64 6.28 3 4 |r|)) :=
              mul_le_mul (abs_integral_cos_le r t hr) hb (abs_nonneg _) (by positivity)
          _ = _ := by
              have := abs_pos.2 hr
              field_simp
    rw [integral_const_mul, integral_comp_abs (f := Sharper.G (1 / 4) 64 6.28 3 4)] at h3
    have := mul_le_mul_of_nonneg_left Sharper.G_prob (sq_nonneg β)
    linarith
  · have : IsFiniteMeasure (volume.restrict (Set.uIoc (-t) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Set.uIoc]; exact measure_Ioc_lt_top⟩
    refine (hDi.norm.comp_snd _).mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun p => ?_)
    · unfold Function.uncurry
      fun_prop
    · rw [Function.uncurry, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

open Exact

/-! ### Comparison after scaling -/

namespace Sharper

theorem prob_le_scaled {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) {β : ℝ}
    (hβ : ∀ j, c j ≤ β * √(∑ j, c j ^ 2)) (hβ' : β ≤ 0.5) {y : ℝ} (hy : 0 ≤ y) :
    (cube (m + 1)).real {u | |lin c u| < y}
      ≤ nu.real {z | |√(∑ j, c j ^ 2) * z| < y} + 0.10 * β ^ 2 := by
  have hs := norm_pos hc
  have h := prob_sub_normal' (fun j => div_pos (hc j) hs) (Analytic.sum_scale hc)
    (fun j => (div_le_iff₀ hs).2 (hβ j)) hβ' (div_nonneg hy hs.le)
  have e1 : {u : Fin (m + 1) → ℝ | |lin (fun j => c j / √(∑ j, c j ^ 2)) u| < y / √(∑ j, c j ^ 2)}
      = {u | |lin c u| < y} := by
    ext u
    simp only [Set.mem_ofPred_eq, Analytic.lin_scale]
    rw [abs_div, abs_of_pos hs, div_lt_div_iff_of_pos_right hs]
  have e2 : {z : ℝ | |√(∑ j, c j ^ 2) * z| < y} = {z | |z| < y / √(∑ j, c j ^ 2)} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [abs_mul, abs_of_pos hs, lt_div_iff₀' hs]
  rw [e1, ← nu_abs (div_nonneg hy hs.le), ← e2] at h
  linarith [(abs_le.1 h).2]

theorem dens_le_scaled {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) {β : ℝ}
    (hβ : ∀ j, c j ≤ β * √(∑ j, c j ^ 2)) (hβ' : β ≤ 0.5) (x : ℝ) :
    dens c x ≤ gauss (x / √(∑ j, c j ^ 2)) / √(∑ j, c j ^ 2) + 0.15 * β ^ 2 / √(∑ j, c j ^ 2) := by
  have hs := norm_pos hc
  have h := dens_sub_normal' (fun j => div_pos (hc j) hs) (Analytic.sum_scale hc)
    (fun j => (div_le_iff₀ hs).2 (hβ j)) hβ' (x / √(∑ j, c j ^ 2))
  rw [Analytic.dens_scale c hs] at h
  rw [← add_div, le_div_iff₀ hs]
  linarith [(abs_le.1 h).2]

end Sharper

/-- `GG` against the formula for the normal law, for magnitudes up to half the norm. -/
theorem GG_le_normal' {c : Fin (N + 2) → ℝ} (hc : ∀ j, 0 < c j) {β : ℝ}
    (hβ : ∀ j, others c 0 j ≤ β * √(∑ j, others c 0 j ^ 2)) (hβ' : β ≤ 0.5) {t : ℝ} (ht : 0 ≤ t) :
    GG c t ≤ min 1 (t / c 0) - (hN √(∑ j, others c 0 j ^ 2) |c 0 - t|
      - hN √(∑ j, others c 0 j ^ 2) (c 0 + t)) / (2 * c 0) + 0.10 * β ^ 2 := by
  have h0 := hc 0
  have hc' : ∀ j, 0 < others c 0 j := fun j => hc _
  have hs := norm_pos hc'
  have hq : |c 0 - t| ≤ c 0 + t := abs_le.2 ⟨by linarith, by linarith⟩
  have hd : c 0 + t - |c 0 - t| ≤ 2 * c 0 := by linarith [neg_abs_le (c 0 - t)]
  have hp : 0 ≤ c 0 + t := by linarith
  rw [hN_eq hs, hN_eq hs, ← (sym_nu _).tz_zero h0 ht, GG_window hc ht, ← sub_le_iff_le_add', ← sub_div,
    div_le_iff₀ (by linarith)]
  have h := layer_compare (Key.measurable_lin (others c 0)) (sym_nu √(∑ j, others c 0 j ^ 2)).meas
    (abs_nonneg _) hq fun y hy => Sharper.prob_le_scaled hc' hβ hβ' hy
  simp only [zero_sub, tz_neg hp, tz_eq hp]
  have := mul_le_mul_of_nonneg_left hd (show 0 ≤ 0.10 * β ^ 2 by positivity)
  linarith

/-- The density against the formula for the normal law, for magnitudes up to half the norm. -/
theorem dens_le_normal' {b : Fin (m + 3) → ℝ} (hb : ∀ j, 0 < b j) (h : b 1 ≤ b 0) {β : ℝ}
    (hβ : ∀ j, small b j ≤ β * √(∑ j, small b j ^ 2)) (hβ' : β ≤ 0.5) {t : ℝ} (ht : 0 ≤ t) :
    dens b t ≤ (2 * min (2 * b 1) (max (b 0 + b 1 - t) 0)
      + hN √(∑ j, small b j ^ 2) |b 0 + b 1 - t| + hN √(∑ j, small b j ^ 2) (b 0 + b 1 + t)
      - hN √(∑ j, small b j ^ 2) |b 0 - b 1 - t| - hN √(∑ j, small b j ^ 2) (b 0 - b 1 + t))
        / (8 * b 0 * b 1) + 0.15 * β ^ 2 / √(∑ j, small b j ^ 2) := by
  have h0 := hb 0
  have h1 := hb 1
  have hD : ∀ j, 0 < small b j := fun j => hb _
  have hs := norm_pos hD
  have hle := Sharper.dens_le_scaled hD hβ hβ'
  simp only [hN_eq hs]
  set s := √(∑ j, small b j ^ 2) with hsdef
  have hp : 0 ≤ b 1 + b 0 := by linarith
  have hq : |b 1 - b 0| ≤ b 1 + b 0 := abs_le.2 ⟨by linarith, by linarith⟩
  set F : ℝ → ℝ := fun x => tz (b 1 + b 0) (b 1 - b 0) (t - x) with hF
  have hFc : Continuous F := (continuous_tz _ _).comp (by fun_prop)
  obtain ⟨iF, eF⟩ := tz_total hp (b 1 - b 0) t
  have hFb : ∀ᵐ x : ℝ, ‖F x‖ ≤ b 1 + b 0 := ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (tz_nonneg hq _)]
    exact tz_le hp _ _
  have ig : Integrable fun x : ℝ => gauss (x / s) / s := (integrable_gauss.comp_div hs.ne').div_const s
  have ig' : Integrable fun x : ℝ => gauss (x / s) / s * F x :=
    ig.mul_bdd hFc.aestronglyMeasurable hFb
  have k1 : ∫ u, F (lin (small b) u) ∂cube (m + 1) = ∫ x, dens (small b) x * F x :=
    Key.integral_lin hD hFc.measurable
  have k2 : ∫ z, F (s * z) ∂nu = ∫ x, gauss (x / s) / s * F x := by
    rw [integral_nu fun z => F (s * z)]
    have h2 := Measure.integral_comp_mul_left (fun x => F x * gauss (x / s)) s
    simp only [mul_div_cancel_left₀ _ hs.ne'] at h2
    rw [h2, abs_of_pos (inv_pos.2 hs), smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show s⁻¹ * (F x * gauss (x / s)) = gauss (x / s) / s * F x
    ring
  have k3 : ∫ x, dens (small b) x * F x
      ≤ ∫ x, (gauss (x / s) / s * F x + 0.15 * β ^ 2 / s * F x) := by
    refine integral_mono ((integrable_dens hD).mul_bdd hFc.aestronglyMeasurable hFb)
      (ig'.add (iF.const_mul _)) fun x => ?_
    have := mul_le_mul_of_nonneg_right (hle x) (tz_nonneg hq (t - x))
    rw [add_mul] at this
    exact this
  rw [integral_add ig' (iF.const_mul _), ← k1, ← k2, integral_const_mul, eF] at k3
  have k4 := (sym_nu s).tz_dens h1 h ht
  rw [dens_window hb, div_le_iff₀ (by positivity)]
  refine k3.trans (le_of_eq ?_)
  rw [show ∫ z, F (s * z) ∂nu = _ from k4]
  field_simp
  ring

/-! ### Density constants -/

namespace Sharper

open Real

/-- The bound for the characteristic function: normal, plus a power beyond `π / ρ`. -/
noncomputable def E (ρ q r : ℝ) : ℝ :=
  r ^ 0 * exp (-(1 / 6) * r ^ 2) + (Set.Ioi (π / ρ)).indicator (fun r => (ρ * r) ^ (-q)) r

theorem E_int {ρ q : ℝ} (hρ : 0 < ρ) (hq : 1 < q) : IntegrableOn (E ρ q) (Set.Ioi 0) ∧
    ∫ r in Set.Ioi (0 : ℝ), E ρ q r ≤ 2.171 + π ^ (-(q - 1)) / (ρ * (q - 1)) := by
  have hπ := Real.pi_pos
  have e0 : ρ * (π / ρ) = π := by field_simp
  have hlt : -q < -1 := by linarith
  have i1 : IntegrableOn (fun r : ℝ => (ρ * r) ^ (-q)) (Set.Ioi (π / ρ)) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (fun r : ℝ => r ^ (-q)) _ hρ, e0]
    exact integrableOn_Ioi_rpow_of_lt hlt hπ
  have e1 : ∫ r in Set.Ioi (π / ρ), (ρ * r) ^ (-q) = π ^ (-(q - 1)) / (ρ * (q - 1)) := by
    rw [integral_comp_mul_left_Ioi (fun r : ℝ => r ^ (-q)) _ hρ, e0, integral_Ioi_rpow_of_lt hlt hπ,
      smul_eq_mul, show -q + 1 = -(q - 1) by ring, neg_div_neg_eq]
    have : q - 1 ≠ 0 := by linarith
    field_simp
  have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioi (π / ρ) = Set.Ioi (π / ρ) := by
    rw [Set.Ioi_inter_Ioi, sup_of_le_right (by positivity)]
  have i2 : IntegrableOn ((Set.Ioi (π / ρ)).indicator fun r : ℝ => (ρ * r) ^ (-q)) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 i1).integrableOn
  refine ⟨(mom_int 0).add i2, ?_⟩
  unfold E
  rw [integral_add (mom_int 0) i2, setIntegral_indicator measurableSet_Ioi, hsub, e1]
  linarith [mom_zero]

theorem chf_le_E {c : Fin N → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1) {ρ q : ℝ}
    (hρ0 : 0 < ρ) (hq : q * ρ ^ 2 ≤ 1) (hρ : ∀ j, c j ≤ ρ) (t : ℝ) : |chf c t| ≤ E ρ q |t| := by
  have hπ := Real.pi_gt_three
  rw [← chf_abs]
  have ht := abs_nonneg t
  generalize |t| = r at *
  unfold E
  rw [pow_zero, one_mul, show -(1 / 6) * r ^ 2 = -(r ^ 2 / 6) by ring]
  rcases le_or_gt r (π / ρ) with h | h
  · have hb := chf_gauss hc hρ hsum ht ((le_div_iff₀ hρ0).1 h)
    rw [abs_of_nonneg hb.1, Set.indicator_of_notMem (by simpa using h), add_zero]
    exact hb.2
  · have h' := (div_lt_iff₀ hρ0).1 h
    have hr : 0 < r := lt_trans (by positivity) h
    refine (chf_tail hc hρ0 hρ hsum h'.le).trans ?_
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), Real.rpow_def_of_pos (by positivity), mul_comm ρ r]
    refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
    have h1 : q ≤ 1 / ρ ^ 2 := (le_div_iff₀ (by positivity)).2 hq
    have := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by linarith : 1 ≤ r * ρ))
    linarith

/-- Density constant `K` for magnitudes at most `ρ` times the norm, from a power bound with exponent
`q ≤ 1 / ρ ^ 2`. -/
theorem dens_const {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) {ρ q P K : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 13 / 20) (hq : 1 < q) (hq' : q * ρ ^ 2 ≤ 1) (hP : π ^ (-(q - 1)) ≤ P)
    (hK0 : 0 ≤ K) (hK : 2.171 + P / (ρ * (q - 1)) ≤ K * 3.1415)
    (hρ : ∀ j, c j ≤ ρ * √(∑ j, c j ^ 2)) (x : ℝ) : dens c x * √(∑ j, c j ^ 2) ≤ K := by
  have hs := norm_pos hc
  have hsum := sum_scale hc
  have hπ := Real.pi_gt_d4
  set s := √(∑ j, c j ^ 2) with hsdef
  have hm : 1 ≤ m := by
    by_contra hm
    obtain rfl : m = 0 := by omega
    have h0 := hρ 0
    rw [hsdef, Fin.sum_univ_one, Real.sqrt_sq (hc 0).le] at h0
    nlinarith [hc 0]
  have hc' : ∀ j, 0 < c j / s := fun j => div_pos (hc j) hs
  have hρ' : ∀ j, c j / s ≤ ρ := fun j => (div_le_iff₀ hs).2 (hρ j)
  have hint := integrable_chf hc' (fun j => (hρ' j).trans hρ1) hsum
  obtain ⟨i, e⟩ := E_int hρ0 hq
  rw [← dens_scale c hs, dens_inversion hm hc' hint, inv_mul_le_iff₀ (by positivity)]
  have h1 : ∫ t, Real.cos (t * (x / s)) * chf (fun j => c j / s) t ≤ ∫ t, E ρ q |t| := by
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le (abs_int i) (ae_of_all _ fun t => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (chf_le_E hc' hsum hρ0 hq' hρ' t)
  rw [integral_comp_abs (f := E ρ q)] at h1
  have h2 : π ^ (-(q - 1)) / (ρ * (q - 1)) ≤ P / (ρ * (q - 1)) :=
    div_le_div_of_nonneg_right hP (mul_nonneg hρ0.le (by linarith))
  have h3 := mul_le_mul_of_nonneg_left hπ.le hK0
  linarith

theorem pi_pow_le {P : ℝ} (hP : 0 < P) {a b : ℕ} (hb : b ≠ 0) (h : P ^ b ≤ 3.1415 ^ a) :
    π ^ (-((a : ℝ) / b)) ≤ 1 / P := by
  have hπ := Real.pi_pos
  rw [Real.rpow_neg hπ.le, ← one_div]
  refine one_div_le_one_div_of_le hP (le_of_pow_le_pow_left₀ hb (by positivity) ?_)
  rw [← Real.rpow_natCast (π ^ ((a : ℝ) / b)), ← Real.rpow_mul hπ.le,
    div_mul_cancel₀ _ (by exact_mod_cast hb), Real.rpow_natCast]
  exact h.trans (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le _)

end Sharper

/-- If no magnitude is more than `0.55` times the norm, the density is at most `0.71` divided by it. -/
theorem dens_mul_norm_le_of_55 {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j)
    (hρ : ∀ j, c j ≤ 0.55 * √(∑ j, c j ^ 2)) (x : ℝ) : dens c x * √(∑ j, c j ^ 2) ≤ 0.71 := by
  have hP := Sharper.pi_pow_le (P := 13.9) (by norm_num) (a := 23) (b := 10) (by norm_num) (by norm_num)
  refine Sharper.dens_const hc (q := 33 / 10) (P := 1 / 13.9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (le_trans (le_of_eq ?_) hP) (by norm_num) (by norm_num) hρ x
  norm_num

/-- If no magnitude is more than `0.6` times the norm, the density is at most `0.731` divided by it. -/
theorem dens_mul_norm_le_of_60 {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j)
    (hρ : ∀ j, c j ≤ 0.6 * √(∑ j, c j ^ 2)) (x : ℝ) : dens c x * √(∑ j, c j ^ 2) ≤ 0.731 := by
  have hP := Sharper.pi_pow_le (P := 7.65) (by norm_num) (a := 16) (b := 9) (by norm_num) (by norm_num)
  refine Sharper.dens_const hc (q := 25 / 9) (P := 1 / 7.65) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (le_trans (le_of_eq ?_) hP) (by norm_num) (by norm_num) hρ x
  norm_num

/-! ### The mean absolute value with a large entry -/

namespace Sharper

open Real

theorem abs_unif_le {a : ℝ} (ha : 0 < a) (V : ℝ) :
    ∫ x, |a * x + V| ∂unif ≤ a / 2 + V ^ 2 / (2 * a) := by
  have hii : ∀ p q : ℝ, IntervalIntegrable (fun x => a * x + V) volume p q := fun p q =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi : ∀ p q : ℝ, IntervalIntegrable (fun x => |a * x + V|) volume p q := fun p q =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hd : ∀ x : ℝ, HasDerivAt (fun x => a * (x ^ 2 / 2) + V * x) (a * x + V) x := by
    intro x
    refine ((((hasDerivAt_pow 2 x).div_const 2).const_mul a).add
      ((hasDerivAt_id' x).const_mul V)).congr_deriv ?_
    push_cast
    ring
  have hI : ∀ p q : ℝ, ∫ x in p..q, (a * x + V)
      = a * (q ^ 2 / 2) + V * q - (a * (p ^ 2 / 2) + V * p) := fun p q =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hii _ _)
  have pos : ∀ p q : ℝ, p ≤ q → 0 ≤ a * p + V → ∫ x in p..q, |a * x + V|
      = a * (q ^ 2 / 2) + V * q - (a * (p ^ 2 / 2) + V * p) := by
    intro p q hpq h
    rw [← hI]
    refine intervalIntegral.integral_congr fun x hx => abs_of_nonneg ?_
    rw [Set.uIcc_of_le hpq] at hx
    nlinarith [hx.1]
  have neg : ∀ p q : ℝ, p ≤ q → a * q + V ≤ 0 → ∫ x in p..q, |a * x + V|
      = -(a * (q ^ 2 / 2) + V * q - (a * (p ^ 2 / 2) + V * p)) := by
    intro p q hpq h
    rw [← hI, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => abs_of_nonpos ?_
    rw [Set.uIcc_of_le hpq] at hx
    nlinarith [hx.2]
  have e : a / 2 + V ^ 2 / (2 * a) = (a ^ 2 + V ^ 2) / (2 * a) := by field_simp
  rw [integral_unif_eq]
  rcases le_or_gt a V with h | h
  · rw [pos _ _ (by norm_num) (by linarith), e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - V)]
  rcases le_or_gt V (-a) with h' | h'
  · rw [neg _ _ (by norm_num) (by linarith), e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a + V)]
  have hx1 : -1 ≤ -V / a := by rw [le_div_iff₀ ha]; linarith
  have hx2 : -V / a ≤ 1 := by rw [div_le_iff₀ ha]; linarith
  have h0 : a * (-V / a) + V = 0 := by field_simp; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (-V / a)) (hi _ _),
    neg _ _ hx1 h0.le, pos _ _ hx2 h0.ge]
  refine le_of_eq ?_
  field_simp
  ring

theorem abs_large {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (hsum : ∑ j, c j ^ 2 = 1)
    {i : Fin (m + 1)} (hi : 1 / 2 ≤ c i) :
    283 / 625 ≤ ∫ u, |lin c u| ∂cube (m + 1) ∧ ∫ u, |lin c u| ∂cube (m + 1) ≤ 1 / 2 := by
  rw [integral_split c i (F := fun x => |x|) continuous_abs]
  have ha := hc i
  have hs := sum_others c i
  rw [hsum] at hs
  have hS : ∑ j, others c i j ^ 2 = 1 - c i ^ 2 := by linarith
  have h2 := lin_sq m (others c i)
  have h4 := lin_four m (others c i)
  rw [hS] at h2 h4
  have hS0 : 0 ≤ 1 - c i ^ 2 := by
    rw [← hS]
    exact sum_nonneg fun j _ => sq_nonneg _
  generalize c i = a at *
  have i2 := (integrable_comp_lin (others c i) (F := fun x => x ^ 2) (by fun_prop)).div_const (2 * a)
  have i4 := (integrable_comp_lin (others c i) (F := fun x => x ^ 4) (by fun_prop)).div_const
    (32 * a ^ 3)
  have j2 : Integrable (fun w => a / 2 + lin (others c i) w ^ 2 / (2 * a)) (cube m) :=
    (integrable_const _).add i2
  have j : Integrable (fun w => ∫ x, |a * x + lin (others c i) w| ∂unif) (cube m) := by
    have hcont : Continuous fun V : ℝ => ∫ x, |a * x + V| ∂unif := by
      simp only [integral_unif_eq]
      refine continuous_const.mul ?_
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
    exact integrable_comp_lin (others c i) hcont
  have ha1 : a ≤ 1 := by nlinarith
  constructor
  · refine le_trans ?_ (integral_mono_ae (j2.sub i4) j (ae_of_all _ fun w => abs_unif_ge ha _))
    simp only [Pi.sub_apply]
    rw [integral_sub j2 i4, integral_add (integrable_const _) i2,
      integral_const, probReal_univ, one_smul, integral_div, integral_div, h2]
    have h5 : (∫ w, lin (others c i) w ^ 4 ∂cube m) / (32 * a ^ 3)
        ≤ ((1 - a ^ 2) ^ 2 / 3) / (32 * a ^ 3) := div_le_div_of_nonneg_right h4 (by positivity)
    have key : 0 ≤ 31 * a ^ 4 - 27168 / 625 * a ^ 3 + 18 * a ^ 2 - 1 := by
      obtain ⟨w, rfl⟩ : ∃ w, a = w + 1 / 2 := ⟨a - 1 / 2, by ring⟩
      have hw : 0 ≤ w := by linarith
      nlinarith [mul_nonneg hw (sub_nonneg.2 ha1), pow_nonneg hw 3, pow_nonneg hw 4, sq_nonneg w]
    have e : a / 2 + (1 - a ^ 2) / 3 / (2 * a) - (1 - a ^ 2) ^ 2 / 3 / (32 * a ^ 3) - 283 / 625
        = (31 * a ^ 4 - 27168 / 625 * a ^ 3 + 18 * a ^ 2 - 1) / (96 * a ^ 3) := by
      field_simp
      ring
    have : 0 ≤ (31 * a ^ 4 - 27168 / 625 * a ^ 3 + 18 * a ^ 2 - 1) / (96 * a ^ 3) := by positivity
    linarith
  · refine (integral_mono_ae j j2 (ae_of_all _ fun w => abs_unif_le ha _)).trans ?_
    rw [integral_add (integrable_const _) i2, integral_const, probReal_univ, one_smul, integral_div, h2]
    have e : 1 / 2 - (a / 2 + (1 - a ^ 2) / 3 / (2 * a)) = (2 * a - 1) * (1 - a) / (6 * a) := by
      field_simp
      ring
    have : 0 ≤ (2 * a - 1) * (1 - a) / (6 * a) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith

end Sharper

/-- The mean absolute value if some magnitude is at least half the norm. -/
theorem integral_abs_large {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j)
    (h : ∃ j, √(∑ j, c j ^ 2) / 2 ≤ c j) :
    0.4528 * √(∑ j, c j ^ 2) ≤ ∫ u, |lin c u| ∂cube (m + 1) ∧
      ∫ u, |lin c u| ∂cube (m + 1) ≤ √(∑ j, c j ^ 2) / 2 := by
  have hs := norm_pos hc
  have hsum := sum_scale hc
  obtain ⟨i, hi⟩ := h
  set s := √(∑ j, c j ^ 2)
  have key := Sharper.abs_large (fun j => div_pos (hc j) hs) hsum (i := i)
    ((le_div_iff₀ hs).2 (by linarith))
  simp only [lin_scale, abs_div, abs_of_pos hs] at key
  rw [integral_div, le_div_iff₀ hs, div_le_iff₀ hs] at key
  norm_num
  constructor <;> linarith [key.1, key.2]

/-! ### Bounds for `hh` -/

/-- Lower bound for `hh` near `0` if some magnitude is at least half the norm. -/
theorem hh_ge' {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (h : ∃ j, √(∑ j, c j ^ 2) / 2 ≤ c j)
    (t : ℝ) : 0.4528 * √(∑ j, c j ^ 2) - t ≤ hh c t := by
  have h1 := (integral_abs_large hc h).1
  have i := (sym_lin c).int.abs
  have h2 : ∫ u, (|lin c u| - t) ∂cube (m + 1) ≤ hh c t :=
    integral_mono (i.sub (integrable_const t)) ((sym_lin c).int_H t) fun _ => le_max_left _ _
  rw [integral_sub i (integrable_const t), integral_const, probReal_univ, one_smul] at h2
  linarith

/-- Constant upper bound for `hh` if some magnitude is at least half the norm. -/
theorem hh_le_const' {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j)
    (h : ∃ j, √(∑ j, c j ^ 2) / 2 ≤ c j) {t : ℝ} (ht : 0 ≤ t) : hh c t ≤ √(∑ j, c j ^ 2) / 2 :=
  (integral_mono ((sym_lin c).int_H t) (sym_lin c).int.abs fun _ =>
    max_le (by linarith) (abs_nonneg _)).trans (integral_abs_large hc h).2

namespace Sharper

theorem int_tent (c : Fin N → ℝ) (t : ℝ) : Integrable (fun u => max (t - |lin c u|) 0) (cube N) :=
  integrable_comp_lin c (F := fun x => max (t - |x|) 0) (by fun_prop)

/-- `E (|Z| - t)⁺ = E |Z| - t + E (t - |Z|)⁺`. -/
theorem hh_eq (c : Fin N → ℝ) (t : ℝ) :
    hh c t = ∫ u, |lin c u| ∂cube N - t + ∫ u, max (t - |lin c u|) 0 ∂cube N := by
  have i := (sym_lin c).int.abs
  have i1 : Integrable (fun u => |lin c u| - t) (cube N) := i.sub (integrable_const t)
  have h1 : hh c t = ∫ u, (|lin c u| - t + max (t - |lin c u|) 0) ∂cube N := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show max (|lin c u| - t) 0 = |lin c u| - t + max (t - |lin c u|) 0
    simp only [max_def]
    split_ifs <;> linarith
  rw [h1, integral_add i1 (int_tent c t), integral_sub i (integrable_const t), integral_const,
    probReal_univ, one_smul]

theorem tent_sub_le {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) {K : ℝ}
    (hK : ∀ x, dens c x * √(∑ j, c j ^ 2) ≤ K) {t r : ℝ} (ht : 0 ≤ t) (hr : t ≤ r) :
    ∫ u, max (r - |lin c u|) 0 ∂cube (m + 1) - ∫ u, max (t - |lin c u|) 0 ∂cube (m + 1)
      ≤ K / √(∑ j, c j ^ 2) * (r ^ 2 - t ^ 2) := by
  have hs := norm_pos hc
  obtain ⟨i0, e0⟩ := tent ht
  obtain ⟨i1, e1⟩ := tent (ht.trans hr)
  have hF : Continuous fun x : ℝ => max (r - |x|) 0 - max (t - |x|) 0 := by fun_prop
  have h0 : ∀ x : ℝ, 0 ≤ max (r - |x|) 0 - max (t - |x|) 0 := fun x =>
    sub_nonneg.2 (max_le_max (by linarith) le_rfl)
  rw [← integral_sub (int_tent c r) (int_tent c t), ← e0, ← e1, ← integral_sub i1 i0,
    ← integral_const_mul, Key.integral_lin hc hF.measurable]
  refine integral_mono ((integrable_dens hc).mul_bdd (c := r) hF.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)) ((i1.sub i0).const_mul _) fun x => ?_
  · rw [Real.norm_of_nonneg (h0 x)]
    have h1 : max (r - |x|) 0 ≤ r := max_le (by linarith [abs_nonneg x]) (ht.trans hr)
    linarith [le_max_right (t - |x|) 0]
  · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hs).2 (hK x)) (h0 x)

end Sharper

/-- Quadratic upper bound for `hh` if some magnitude is at least half the norm. -/
theorem hh_le_quad' {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j)
    (h : ∃ j, √(∑ j, c j ^ 2) / 2 ≤ c j) {K : ℝ} (hK : ∀ x, dens c x * √(∑ j, c j ^ 2) ≤ K) {t : ℝ}
    (ht : 0 ≤ t) : hh c t ≤ √(∑ j, c j ^ 2) / 2 - t + K * t ^ 2 / √(∑ j, c j ^ 2) := by
  have h1 := Sharper.tent_sub_le hc hK le_rfl ht
  have h2 : ∫ u, max (0 - |lin c u|) 0 ∂cube (m + 1) = 0 := by
    have h3 : ∀ u, max (0 - |lin c u|) 0 = 0 := fun u =>
      max_eq_right (by linarith [abs_nonneg (lin c u)])
    simp only [h3, integral_zero]
  have e : K / √(∑ j, c j ^ 2) * (t ^ 2 - 0 ^ 2) = K * t ^ 2 / √(∑ j, c j ^ 2) := by ring
  rw [h2, e] at h1
  rw [Sharper.hh_eq]
  linarith [(integral_abs_large hc h).2]

/-- Quadratic lower bound for `hh`. -/
theorem hh_ge_quad {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) {K : ℝ}
    (hK : ∀ x, dens c x * √(∑ j, c j ^ 2) ≤ K) (hK0 : 0 < K) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ √(∑ j, c j ^ 2) / (2 * K)) :
    K * (√(∑ j, c j ^ 2) / (2 * K) - t) ^ 2 / √(∑ j, c j ^ 2) ≤ hh c t := by
  have hs := norm_pos hc
  have h1 := Sharper.tent_sub_le hc hK ht ht'
  have h2 := hh_nonneg c (√(∑ j, c j ^ 2) / (2 * K))
  rw [Sharper.hh_eq] at h2 ⊢
  generalize √(∑ j, c j ^ 2) = s at *
  have e : K * (s / (2 * K) - t) ^ 2 / s
      = s / (2 * K) - t - K / s * ((s / (2 * K)) ^ 2 - t ^ 2) := by
    field_simp
    ring
  linarith

end Shepp
