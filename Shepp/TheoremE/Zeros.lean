import Shepp.RecordsUpper
import Shepp.Zeros

/-!
# Few edges give few real zeros

`c l = log |a l|`. If all other points `(l, c l)` lie at least `8 m` below the line through each pair
of neighbours of `S`, then the polynomial has at most two real zeros for each pair.
-/

open Finset

namespace Shepp.Lower

variable {m : ℕ}

/-- Minus the slope of the line through the pair `p`: the two terms are equally large at
`|x| = exp (ypt c p)`. -/
noncomputable def ypt (c : Fin (m + 1) → ℝ) (p : Fin (m + 1) × Fin (m + 1)) : ℝ :=
  -((c p.2 - c p.1) / ((p.2 : ℝ) - (p.1 : ℝ)))

/-- All other points lie at least `g` below the line through the pair `p`. -/
def Gap (c : Fin (m + 1) → ℝ) (g : ℝ) (p : Fin (m + 1) × Fin (m + 1)) : Prop :=
  ∀ l, l ≠ p.1 → l ≠ p.2 → c l + g ≤ c p.1 - ypt c p * ((l : ℝ) - (p.1 : ℝ))

theorem cast_lt {i j : Fin (m + 1)} (h : i < j) : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
  exact_mod_cast h

theorem line_snd (c : Fin (m + 1) → ℝ) {p : Fin (m + 1) × Fin (m + 1)} (hp : p.1 < p.2) :
    c p.2 = c p.1 - ypt c p * ((p.2 : ℝ) - (p.1 : ℝ)) := by
  have h : ((p.2 : ℝ) - (p.1 : ℝ)) ≠ 0 := by have := cast_lt hp; linarith
  unfold ypt
  field_simp
  ring

theorem Gap.le_line {c : Fin (m + 1) → ℝ} {g : ℝ} {p : Fin (m + 1) × Fin (m + 1)}
    (h : Gap c g p) (hg : 0 ≤ g) (hp : p.1 < p.2) (l : Fin (m + 1)) :
    c l ≤ c p.1 - ypt c p * ((l : ℝ) - (p.1 : ℝ)) := by
  by_cases h1 : l = p.1
  · subst h1; simp
  by_cases h2 : l = p.2
  · subst h2; exact (line_snd c hp).le
  · linarith [h l h1 h2]

theorem exists_right {S : Finset (Fin (m + 1))} {w j : Fin (m + 1)} (hw : w ∈ S) (hj : j ∈ S)
    (hwj : w < j) : ∃ i, (w, i) ∈ nbrs S := by
  have hT : (S.filter (w < ·)).Nonempty := ⟨j, by simp [hj, hwj]⟩
  have hmem := (S.filter (w < ·)).min'_mem hT
  rw [mem_filter] at hmem
  refine ⟨(S.filter (w < ·)).min' hT, ?_⟩
  simp only [nbrs, mem_filter, mem_product]
  refine ⟨⟨hw, hmem.1⟩, hmem.2, ?_⟩
  rintro k hk ⟨h1, h2⟩
  exact absurd ((S.filter (w < ·)).min'_le k (by simp [hk, h1])) (not_le.mpr h2)

theorem exists_left {S : Finset (Fin (m + 1))} {w j : Fin (m + 1)} (hw : w ∈ S) (hj : j ∈ S)
    (hwj : j < w) : ∃ i, (i, w) ∈ nbrs S := by
  have hT : (S.filter (· < w)).Nonempty := ⟨j, by simp [hj, hwj]⟩
  have hmem := (S.filter (· < w)).max'_mem hT
  rw [mem_filter] at hmem
  refine ⟨(S.filter (· < w)).max' hT, ?_⟩
  simp only [nbrs, mem_filter, mem_product]
  refine ⟨⟨hmem.1, hw⟩, hmem.2, ?_⟩
  rintro k hk ⟨h1, h2⟩
  exact absurd ((S.filter (· < w)).le_max' k (by simp [hk, h2])) (not_le.mpr h1)

theorem mem_nbrs {S : Finset (Fin (m + 1))} {p : Fin (m + 1) × Fin (m + 1)} (hp : p ∈ nbrs S) :
    p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ ∀ k ∈ S, ¬ (p.1 < k ∧ k < p.2) := by
  simp only [nbrs, mem_filter, mem_product] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩

/-! ### No zeros far from the pairs -/

theorem geom_quarter (N : ℕ) : ∑ k ∈ range N, (1 / 4 : ℝ) ^ (k + 1) = (1 - (1 / 4) ^ N) / 3 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; ring

theorem geom_quarter_le (N : ℕ) : ∑ k ∈ range N, (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 3 := by
  rw [geom_quarter]
  have : (0 : ℝ) ≤ (1 / 4) ^ N := by positivity
  linarith

/-- A sum with one term that beats every other term by the factor `exp (2 * distance)`. -/
theorem sum_ne_zero_of_peak (t : Fin (m + 1) → ℝ) (w : Fin (m + 1)) (hw : t w ≠ 0)
    (h : ∀ l, l ≠ w → |t l| ≤ Real.exp (-(2 * |((l : ℕ) : ℝ) - ((w : ℕ) : ℝ)|)) * |t w|) :
    ∑ l, t l ≠ 0 := by
  intro h0
  have hpos : 0 < |t w| := abs_pos.2 hw
  set f : ℕ → ℝ := fun l => if l < w then (1 / 4) ^ ((w : ℕ) - l) else
    if (w : ℕ) < l then (1 / 4) ^ (l - (w : ℕ)) else 0 with hf
  have hquart : ∀ k : ℕ, Real.exp (-(2 * (k : ℝ))) ≤ (1 / 4) ^ k := by
    intro k
    have h1 : Real.exp (-(2 * (k : ℝ))) = Real.exp (-2) ^ k := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [h1]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.add_one_le_exp (1 : ℝ)
    have h4 : 4 ≤ Real.exp 2 := by rw [h2]; nlinarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h4
  have hterm : ∀ l ∈ univ.erase w, |t l| ≤ f l * |t w| := by
    intro l hl
    have hne := ne_of_mem_erase hl
    refine (h l hne).trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hlt' : (l : ℕ) < (w : ℕ) := hlt
      have e : |((l : ℕ) : ℝ) - ((w : ℕ) : ℝ)| = (((w : ℕ) - (l : ℕ) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hlt'.le, abs_sub_comm, abs_of_nonneg]
        exact sub_nonneg.2 (by exact_mod_cast hlt'.le)
      rw [e, hf]
      simp only [hlt', ite_true]
      exact hquart _
    · have hlt' : (w : ℕ) < (l : ℕ) := hlt
      have e : |((l : ℕ) : ℝ) - ((w : ℕ) : ℝ)| = (((l : ℕ) - (w : ℕ) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hlt'.le, abs_of_nonneg]
        exact sub_nonneg.2 (by exact_mod_cast hlt'.le)
      rw [e, hf]
      simp only [hlt', ite_true, not_lt.2 hlt'.le, ite_false]
      exact hquart _
  have hfsum : ∑ l : Fin (m + 1), f l ≤ 2 / 3 := by
    rw [Fin.sum_univ_eq_sum_range f (m + 1)]
    have hwm : (w : ℕ) < m + 1 := w.isLt
    obtain ⟨r, hr⟩ : ∃ r, m + 1 = (w : ℕ) + 1 + r := ⟨m + 1 - ((w : ℕ) + 1), by omega⟩
    rw [hr, sum_range_add, sum_range_succ]
    have e1 : ∑ l ∈ range (w : ℕ), f l = ∑ k ∈ range (w : ℕ), (1 / 4 : ℝ) ^ (k + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      simp only [hf]
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    have e2 : f (w : ℕ) = 0 := by simp [hf]
    have e3 : ∑ k ∈ range r, f ((w : ℕ) + 1 + k) = ∑ k ∈ range r, (1 / 4 : ℝ) ^ (k + 1) := by
      refine sum_congr rfl fun k _ => ?_
      simp only [hf]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
      omega
    rw [e1, e2, e3]
    linarith [geom_quarter_le (w : ℕ), geom_quarter_le r]
  have hfw : f (w : ℕ) = 0 := by simp [hf]
  have h1 : ∑ l ∈ univ.erase w, |t l| ≤ 2 / 3 * |t w| := by
    calc _ ≤ ∑ l ∈ univ.erase w, f l * |t w| := sum_le_sum hterm
      _ = (∑ l ∈ univ.erase w, f l) * |t w| := by rw [sum_mul]
      _ = (∑ l : Fin (m + 1), f l) * |t w| := by
          rw [← add_sum_erase univ (fun l : Fin (m + 1) => f l) (mem_univ w), hfw, zero_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right hfsum hpos.le
  have h2 : t w = -∑ l ∈ univ.erase w, t l := by
    have := add_sum_erase univ t (mem_univ w)
    linarith
  have h3 : |t w| ≤ ∑ l ∈ univ.erase w, |t l| := by
    conv_lhs => rw [h2, abs_neg]
    exact abs_sum_le_sum_abs _ _
  linarith

theorem ne_zero_of_mem_realZeros {a : Fin (m + 1) → ℝ} (ha : a 0 ≠ 0) {x : ℝ}
    (hx : x ∈ realZeros a) : x ≠ 0 := by
  rintro rfl
  apply ha
  have h : ∑ l : Fin (m + 1), a l * (0 : ℝ) ^ (l : ℕ) = 0 := hx
  rw [Fin.sum_univ_succ] at h
  simpa using h

/-- **G1.** Every real zero is near one of the pairs. -/
theorem exists_pair_near {a : Fin (m + 1) → ℝ} (ha : ∀ l, a l ≠ 0) {S : Finset (Fin (m + 1))}
    (h0 : 0 ∈ S) (hl : Fin.last m ∈ S)
    (hgap : ∀ p ∈ nbrs S, Gap (fun l => Real.log |a l|) (8 * m) p) {x : ℝ} (hx : x ∈ realZeros a) :
    x ≠ 0 ∧ ∃ p ∈ nbrs S, |Real.log |x| - ypt (fun l => Real.log |a l|) p| ≤ 2 := by
  have hx0 := ne_zero_of_mem_realZeros (ha 0) hx
  refine ⟨hx0, ?_⟩
  by_contra hcon
  push Not at hcon
  set c : Fin (m + 1) → ℝ := fun l => Real.log |a l| with hc
  set y := Real.log |x| with hy
  have hg : (0 : ℝ) ≤ 8 * m := by positivity
  have habs : ∀ l : Fin (m + 1), |a l * x ^ (l : ℕ)| = Real.exp (c l + (l : ℕ) * y) := by
    intro l
    rw [abs_mul, abs_pow, Real.exp_add, Real.exp_natCast_mul, hc, hy, Real.exp_log (abs_pos.2 (ha l)),
      Real.exp_log (abs_pos.2 hx0)]
  obtain ⟨w, hwS, hmax⟩ := S.exists_max_image (fun l => c l + (l : ℕ) * y) ⟨0, h0⟩
  refine sum_ne_zero_of_peak (fun l => a l * x ^ (l : ℕ)) w
    (mul_ne_zero (ha w) (pow_ne_zero _ hx0)) ?_ hx
  intro l hlw
  rw [habs, habs, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rcases lt_or_gt_of_ne hlw with hlt | hlt
  · obtain ⟨i, hi⟩ := exists_left hwS h0 (lt_of_le_of_lt (Fin.zero_le l) hlt)
    obtain ⟨hiS, -, hiw, -⟩ := mem_nbrs hi
    simp only at hiS hiw
    have h1 := (hgap _ hi).le_line hg hiw l
    have h2 := line_snd c (p := (i, w)) hiw
    have h3 := hmax i hiS
    have h4 := hcon _ hi
    simp only at h1 h2 h3
    set Y := ypt c (i, w)
    have hiw' := cast_lt hiw
    have hlt' := cast_lt hlt
    have h5 : Y ≤ y := by
      by_contra h
      push Not at h
      nlinarith
    rw [abs_of_nonneg (by linarith)] at h4
    rw [abs_of_neg (by linarith)]
    nlinarith
  · obtain ⟨i, hi⟩ := exists_right hwS hl (lt_of_lt_of_le hlt (Fin.le_last l))
    obtain ⟨-, hiS, hiw, -⟩ := mem_nbrs hi
    simp only at hiS hiw
    have h1 := (hgap _ hi).le_line hg hiw l
    have h2 := line_snd c (p := (w, i)) hiw
    have h3 := hmax i hiS
    have h4 := hcon _ hi
    simp only at h1 h2 h3
    set Y := ypt c (w, i)
    have hiw' := cast_lt hiw
    have hlt' := cast_lt hlt
    have h5 : y ≤ Y := by
      by_contra h
      push Not at h
      nlinarith
    rw [abs_of_nonpos (by linarith)] at h4
    rw [abs_of_pos (by linarith)]
    nlinarith

/-! ### At most one zero of each sign near a pair -/

theorem abs_exp_sub_exp_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ |u - v| * Real.exp M := by
  have key : ∀ u v : ℝ, u ≤ M → v ≤ u → Real.exp u - Real.exp v ≤ (u - v) * Real.exp M := by
    intro u v hu hvu
    have h1 := Real.add_one_le_exp (v - u)
    have h2 : Real.exp v = Real.exp u * Real.exp (v - u) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    have h4 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hu) (sub_nonneg.2 hvu)
    rw [h2]
    linarith
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key u v hu h
  · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key v u hv h

/-- The same polynomial cannot vanish at `s * exp (Y + t)` and `s * exp (Y + t')`. -/
theorem no_two_zeros {a : Fin (m + 1) → ℝ} (ha : ∀ l, a l ≠ 0) {p : Fin (m + 1) × Fin (m + 1)}
    (hp : p.1 < p.2) (hgap : Gap (fun l => Real.log |a l|) (8 * m) p) {s t t' : ℝ} (hs : |s| = 1)
    (htt : t < t') (ht : |t| ≤ 2) (ht' : |t'| ≤ 2)
    (h1 : s * Real.exp (ypt (fun l => Real.log |a l|) p + t) ∈ realZeros a)
    (h2 : s * Real.exp (ypt (fun l => Real.log |a l|) p + t') ∈ realZeros a) : False := by
  obtain ⟨i, j⟩ := p
  simp only at hp
  set c : Fin (m + 1) → ℝ := fun l => Real.log |a l| with hc
  set Y := ypt c (i, j) with hY
  have hij := cast_lt hp
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hle : ∀ l : Fin (m + 1), ((l : ℕ) : ℝ) ≤ m := fun l => by
    exact_mod_cast Nat.lt_succ_iff.1 l.isLt
  have hm1 : (1 : ℝ) ≤ m := by linarith [hle j]
  set β : Fin (m + 1) → ℝ := fun l => a l * s ^ (l : ℕ) * Real.exp ((l : ℕ) * Y - c i - (i : ℕ) * Y)
    with hβ
  have hβabs : ∀ l, |β l| = Real.exp (c l + (l : ℕ) * Y - c i - (i : ℕ) * Y) := by
    intro l
    have e : c l + (l : ℕ) * Y - c i - (i : ℕ) * Y = c l + ((l : ℕ) * Y - c i - (i : ℕ) * Y) := by ring
    rw [e, Real.exp_add, hβ, abs_mul, abs_mul, abs_pow, hs, one_pow, mul_one,
      abs_of_pos (Real.exp_pos _), hc, Real.exp_log (abs_pos.2 (ha l))]
  have hzero : ∀ r : ℝ, s * Real.exp (Y + r) ∈ realZeros a →
      ∑ l : Fin (m + 1), β l * Real.exp ((((l : ℕ) : ℝ) - (i : ℕ)) * r) = 0 := by
    intro r hr
    have hr' : ∑ l : Fin (m + 1), a l * (s * Real.exp (Y + r)) ^ (l : ℕ) = 0 := hr
    have : ∀ l : Fin (m + 1), β l * Real.exp ((((l : ℕ) : ℝ) - (i : ℕ)) * r)
        = a l * (s * Real.exp (Y + r)) ^ (l : ℕ) * Real.exp (-(c i + (i : ℕ) * Y + (i : ℕ) * r)) := by
      intro l
      rw [hβ, mul_pow, ← Real.exp_natCast_mul]
      simp only
      rw [mul_assoc (a l * s ^ (l : ℕ)), ← Real.exp_add, ← mul_assoc (a l), mul_assoc (a l * _),
        ← Real.exp_add]
      congr 2
      ring
    simp_rw [this]
    rw [← sum_mul, hr', zero_mul]
  have hdiff : ∑ l : Fin (m + 1), β l * (Real.exp ((((l : ℕ) : ℝ) - (i : ℕ)) * t')
      - Real.exp ((((l : ℕ) : ℝ) - (i : ℕ)) * t)) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, hzero _ h1, hzero _ h2, sub_zero]
  set d : Fin (m + 1) → ℝ := fun l => β l * (Real.exp ((((l : ℕ) : ℝ) - (i : ℕ)) * t')
      - Real.exp ((((l : ℕ) : ℝ) - (i : ℕ)) * t)) with hd
  have hΔ : 0 < t' - t := sub_pos.2 htt
  have habt := abs_le.1 ht
  have habt' := abs_le.1 ht'
  -- the term `j` is large
  have hβj : |β j| = 1 := by
    rw [hβabs, Real.exp_eq_one_iff]
    have := line_snd c (p := (i, j)) hp
    simp only at this
    rw [this]; ring
  have hdj : Real.exp (-(2 * m)) * (t' - t) ≤ |d j| := by
    rw [hd, abs_mul, hβj, one_mul]
    refine le_trans ?_ (le_abs_self _)
    set k := ((j : ℕ) : ℝ) - (i : ℕ) with hk
    have hk1 : 1 ≤ k := by linarith
    have hkm : k ≤ m := by linarith [hle j]
    have e : Real.exp (k * t') = Real.exp (k * t) * Real.exp (k * (t' - t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e1 := Real.add_one_le_exp (k * (t' - t))
    have e2 : t' - t ≤ k * (t' - t) := by nlinarith
    have e3 : Real.exp (-(2 * m)) ≤ Real.exp (k * t) := Real.exp_le_exp.2 (by nlinarith)
    have e4 : Real.exp (k * t) * (t' - t) ≤ Real.exp (k * t) * (Real.exp (k * (t' - t)) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have e5 := mul_le_mul_of_nonneg_right e3 hΔ.le
    rw [e]
    linarith
  -- all other terms are small
  have hdl : ∀ l ∈ univ.erase j, |d l| ≤ m * Real.exp (-(6 * m)) * (t' - t) := by
    intro l hl
    have hlj := ne_of_mem_erase hl
    by_cases hli : l = i
    · subst hli
      simp only [hd, sub_self, zero_mul, mul_zero, abs_zero]
      positivity
    have hk : |((l : ℕ) : ℝ) - (i : ℕ)| ≤ m := by
      rw [abs_le]
      constructor <;> linarith [hle l, hle i, (Nat.cast_nonneg (l : ℕ) : (0 : ℝ) ≤ _)]
    have hb : ∀ r : ℝ, |r| ≤ 2 → (((l : ℕ) : ℝ) - (i : ℕ)) * r ≤ 2 * m := by
      intro r hr
      calc _ ≤ |(((l : ℕ) : ℝ) - (i : ℕ)) * r| := le_abs_self _
        _ = |((l : ℕ) : ℝ) - (i : ℕ)| * |r| := abs_mul _ _
        _ ≤ m * 2 := mul_le_mul hk hr (abs_nonneg _) (by linarith)
        _ = _ := by ring
    have h3 := abs_exp_sub_exp_le (hb t' ht') (hb t ht)
    rw [← mul_sub, abs_mul, abs_of_pos hΔ] at h3
    have h4 : |β l| ≤ Real.exp (-(8 * m)) := by
      rw [hβabs]
      refine Real.exp_le_exp.2 ?_
      have := hgap l hli hlj
      simp only at this
      linarith
    rw [hd, abs_mul]
    calc _ ≤ Real.exp (-(8 * m)) * (|((l : ℕ) : ℝ) - (i : ℕ)| * (t' - t) * Real.exp (2 * m)) :=
          mul_le_mul h4 h3 (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (-(8 * m)) * (m * (t' - t) * Real.exp (2 * m)) := by gcongr
      _ = m * (Real.exp (-(8 * m)) * Real.exp (2 * m)) * (t' - t) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 3; ring
  have h3 : |d j| ≤ m * (m * Real.exp (-(6 * m)) * (t' - t)) := by
    have e : d j = -∑ l ∈ univ.erase j, d l := by
      have := add_sum_erase univ d (mem_univ j)
      linarith
    rw [e, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hdl).trans (le_of_eq ?_))
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  have h4 : Real.exp (-(2 * m)) ≤ m * m * Real.exp (-(6 * m)) := by
    refine le_of_mul_le_mul_right ?_ hΔ
    linarith
  have h5 : Real.exp (-(2 * (m : ℝ))) = Real.exp (2 * m) * Real.exp (2 * m) * Real.exp (-(6 * m)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [h5] at h4
  have h6 := le_of_mul_le_mul_right h4 (Real.exp_pos _)
  have h7 := Real.add_one_le_exp (2 * (m : ℝ))
  nlinarith

/-- **G2.** Two zeros of the same sign near the same pair are equal. -/
theorem zero_unique_near {a : Fin (m + 1) → ℝ} (ha : ∀ l, a l ≠ 0) {p : Fin (m + 1) × Fin (m + 1)}
    (hp : p.1 < p.2) (hgap : Gap (fun l => Real.log |a l|) (8 * m) p) {x x' : ℝ}
    (hx : x ∈ realZeros a) (hx' : x' ∈ realZeros a) (hsign : 0 < x * x')
    (h : |Real.log |x| - ypt (fun l => Real.log |a l|) p| ≤ 2)
    (h' : |Real.log |x'| - ypt (fun l => Real.log |a l|) p| ≤ 2) : x = x' := by
  obtain ⟨s, hs, e, e'⟩ : ∃ s : ℝ, |s| = 1 ∧ x = s * Real.exp (Real.log |x|) ∧
      x' = s * Real.exp (Real.log |x'|) := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨1, abs_one, ?_, ?_⟩
      · rw [Real.exp_log (abs_pos.2 h1.ne'), abs_of_pos h1, one_mul]
      · rw [Real.exp_log (abs_pos.2 h2.ne'), abs_of_pos h2, one_mul]
    · refine ⟨-1, by simp, ?_, ?_⟩
      · rw [Real.exp_log (abs_pos.2 h1.ne), abs_of_neg h1]; ring
      · rw [Real.exp_log (abs_pos.2 h2.ne), abs_of_neg h2]; ring
  set Y := ypt (fun l => Real.log |a l|) p with hY
  have e1 : x = s * Real.exp (Y + (Real.log |x| - Y)) := by rw [add_sub_cancel]; exact e
  have e2 : x' = s * Real.exp (Y + (Real.log |x'| - Y)) := by rw [add_sub_cancel]; exact e'
  rcases lt_trichotomy (Real.log |x|) (Real.log |x'|) with hlt | heq | hlt
  · exact (no_two_zeros ha hp hgap hs (sub_lt_sub_right hlt Y) h h' (e1 ▸ hx) (e2 ▸ hx')).elim
  · rw [e, e', heq]
  · exact (no_two_zeros ha hp hgap hs (sub_lt_sub_right hlt Y) h' h (e2 ▸ hx') (e1 ▸ hx)).elim

/-- **G3.** At most two real zeros for each pair of neighbours. -/
theorem ncard_le_of_gap {a : Fin (m + 1) → ℝ} (ha : ∀ l, a l ≠ 0) {S : Finset (Fin (m + 1))}
    (h0 : 0 ∈ S) (hl : Fin.last m ∈ S)
    (hgap : ∀ p ∈ nbrs S, Gap (fun l => Real.log |a l|) (8 * m) p) :
    (realZeros a).ncard ≤ 2 * #(nbrs S) := by
  classical
  have hex : ∀ x : ℝ, ∃ p, x ∈ realZeros a →
      p ∈ nbrs S ∧ |Real.log |x| - ypt (fun l => Real.log |a l|) p| ≤ 2 := by
    intro x
    by_cases hx : x ∈ realZeros a
    · obtain ⟨-, p, hp, h⟩ := exists_pair_near ha h0 hl hgap hx
      exact ⟨p, fun _ => ⟨hp, h⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hx⟩
  choose q hq using hex
  have hcard : #(nbrs S ×ˢ (univ : Finset Bool)) = 2 * #(nbrs S) := by
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  rw [← hcard, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun x => (q x, decide (0 < x))) ?_ ?_ (Finset.finite_toSet _)
  · intro x hx
    exact mem_coe.2 (mem_product.2 ⟨(hq x hx).1, mem_univ _⟩)
  · intro x hx x' hx' h
    simp only [Prod.mk.injEq, decide_eq_decide] at h
    have h1 := hq x hx
    have h2 := hq x' hx'
    rw [← h.1] at h2
    have hx0 := ne_zero_of_mem_realZeros (ha 0) hx
    have hx0' := ne_zero_of_mem_realZeros (ha 0) hx'
    refine zero_unique_near ha (mem_nbrs h1.1).2.2.1 (hgap _ h1.1) hx hx' ?_ h1.2 h2.2
    rcases lt_or_gt_of_ne hx0 with hn | hn
    · have : x' < 0 := lt_of_le_of_ne (not_lt.1 fun hc => absurd (h.2.2 hc) (not_lt.2 hn.le)) hx0'
      exact mul_pos_of_neg_of_neg hn this
    · exact mul_pos hn (h.2.1 hn)

end Shepp.Lower
