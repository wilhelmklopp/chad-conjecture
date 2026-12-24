import Shepp.Exponents.Basic

/-!
# The two largest magnitudes

`Fc b` and `JJ b` are bounded by means of explicit functions of `x = |Σ_D|`, where `D` are all magnitudes
but the largest two. The main inequality `Fc b + 9/10 * JJ b ≤ 1 + 9/10 * qq b` then follows from a
pointwise inequality in `x`. It is proved here if the small magnitudes are very small and if the largest
magnitude is large.
-/

open MeasureTheory Finset

namespace Shepp

open ContinuousModel (sn sn_of_nonneg sn_of_neg)

variable {m N : ℕ}

/-- Facts about `Z = lin c u` with `s = √(∑ c j ^ 2)` that are proved elsewhere. -/
structure WFacts (c : Fin (m + 1) → ℝ) : Prop where
  W1 : 0.45 * √(∑ j, c j ^ 2) ≤ ∫ u, |lin c u| ∂cube (m + 1)
  W2 : ∫ u, |lin c u| ∂cube (m + 1) ≤ 0.578 * √(∑ j, c j ^ 2)
  W3 : ∫ u, (lin c u) ^ 2 ∂cube (m + 1) = √(∑ j, c j ^ 2) ^ 2 / 3
  W4 : ∫ u, (lin c u) ^ 4 ∂cube (m + 1) ≤ √(∑ j, c j ^ 2) ^ 4 / 3
  W5 : ∀ x, dens c x * √(∑ j, c j ^ 2) ≤ 0.7693
  W6 : (∀ j, c j ≤ √(∑ l, c l ^ 2) / 2) → ∀ x, dens c x * √(∑ j, c j ^ 2) ≤ 0.7

namespace Rows

/-! ### Indices -/

theorem small_apply (b : Fin (m + 2) → ℝ) (j : Fin m) : small b j = b j.succ.succ := by
  simp [small, others]

theorem others_zero_zero (b : Fin (m + 2) → ℝ) : others b 0 0 = b 1 := by simp [others]

theorem others_one_zero (b : Fin (m + 2) → ℝ) : others b 1 0 = b 0 := by simp [others]

theorem others_one_small (b : Fin (m + 2) → ℝ) : others (others b 1) 0 = small b := by
  funext j
  simp [small, others]

theorem others_pos {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (i : Fin (m + 1)) (j : Fin m) :
    0 < others b i j := hb _

theorem lin_cons_two (b : Fin (m + 2) → ℝ) (x y : ℝ) (e : Fin m → ℝ) :
    lin b (Fin.cons x (Fin.cons y e : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ)
      = b 0 * x + (b 1 * y + lin (small b) e) := by
  simp [lin, Fin.sum_univ_succ, small_apply]

/-! ### Means over signs -/

theorem avg_add (F G : (Fin N → ℝ) → ℝ) :
    avgSign (fun e => F e + G e) = avgSign F + avgSign G := by
  simp only [avgSign, sum_add_distrib, add_div]

theorem avg_sum {ι : Type*} (s : Finset ι) (F : ι → (Fin N → ℝ) → ℝ) :
    avgSign (fun e => ∑ i ∈ s, F i e) = ∑ i ∈ s, avgSign (F i) := by
  simp only [avgSign]
  rw [sum_comm, sum_div]

theorem avg_cons (F : (Fin (m + 1) → ℝ) → ℝ) :
    avgSign F = (avgSign (fun e => F (Fin.cons 1 e : Fin (m + 1) → ℝ))
      + avgSign fun e => F (Fin.cons (-1) e : Fin (m + 1) → ℝ)) / 2 := by
  simpa only [Fin.insertNth_zero'] using ContinuousModel.avgSign_succ 0 F

theorem avg_neg (F : (Fin N → ℝ) → ℝ) : avgSign (fun e => F (-e)) = avgSign F := by
  unfold avgSign
  congr 1
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.boolNot) _ _ fun e => ?_
  show F (-fun j => sg (e j)) = F _
  congr 1
  funext j
  cases h : e j <;> simp [sg, h]

theorem avg_symm (F : (Fin N → ℝ) → ℝ) : avgSign F = avgSign fun e => (F e + F (-e)) / 2 := by
  have h : (fun e => (F e + F (-e)) / 2) = fun e => 1 / 2 * F e + 1 / 2 * F (-e) := by
    funext e
    ring
  rw [h, Key.avgSign_add_mul, avg_neg]
  ring

/-- One sign first. -/
theorem avg_one (c : Fin (m + 1) → ℝ) (Φ : ℝ → ℝ) :
    avgSign (fun e => Φ (lin c e))
      = avgSign fun e => (Φ (c 0 + lin (others c 0) e) + Φ (-c 0 + lin (others c 0) e)) / 2 := by
  rw [ContinuousModel.avgSign_succ 0]
  simp only [Key.lin_insertNth, mul_one, mul_neg]
  simp only [avgSign, ← sum_div, sum_add_distrib]
  ring

/-- The signs of the largest two magnitudes first. -/
theorem avg_two (b : Fin (m + 2) → ℝ) (Φ : ℝ → (Fin m → ℝ) → ℝ) :
    avgSign (fun e : Fin (m + 2) → ℝ => Φ (lin b e) fun j => e j.succ.succ)
      = avgSign fun e => (Φ (b 0 + b 1 + lin (small b) e) e + Φ (b 0 - b 1 + lin (small b) e) e
        + Φ (-b 0 + b 1 + lin (small b) e) e + Φ (-b 0 - b 1 + lin (small b) e) e) / 4 := by
  have h (x : ℝ) : avgSign (fun e : Fin (m + 1) → ℝ =>
      Φ (lin b (Fin.cons x e : Fin (m + 2) → ℝ)) fun j => (Fin.cons x e : Fin (m + 2) → ℝ) j.succ.succ)
      = (avgSign (fun e => Φ (b 0 * x + (b 1 * 1 + lin (small b) e)) e)
        + avgSign fun e => Φ (b 0 * x + (b 1 * -1 + lin (small b) e)) e) / 2 := by
    rw [avg_cons]
    simp only [lin_cons_two, Fin.cons_succ]
  rw [avg_cons, h, h]
  have e1 : ∀ S : ℝ, b 0 * 1 + (b 1 * 1 + S) = b 0 + b 1 + S := fun S => by ring
  have e2 : ∀ S : ℝ, b 0 * 1 + (b 1 * -1 + S) = b 0 - b 1 + S := fun S => by ring
  have e3 : ∀ S : ℝ, b 0 * -1 + (b 1 * 1 + S) = -b 0 + b 1 + S := fun S => by ring
  have e4 : ∀ S : ℝ, b 0 * -1 + (b 1 * -1 + S) = -b 0 - b 1 + S := fun S => by ring
  simp only [e1, e2, e3, e4]
  simp only [avgSign, ← sum_div, sum_add_distrib]
  ring

/-! ### Moments of `|Σ|` -/

theorem avg_cos_add (c : Fin N → ℝ) (ω t : ℝ) :
    avgSign (fun e => Real.cos (t + ω * lin c e)) = Real.cos t * ∏ j, Real.cos (ω * c j) := by
  induction N generalizing t with
  | zero => simp [avgSign, lin]
  | succ N ih =>
    have h (x : ℝ) : avgSign (fun e : Fin N → ℝ =>
        Real.cos (t + ω * lin c (Fin.cons x e : Fin (N + 1) → ℝ)))
        = Real.cos (t + ω * c 0 * x) * ∏ j : Fin N, Real.cos (ω * c j.succ) := by
      rw [← ih (fun j => c j.succ) (t + ω * c 0 * x)]
      refine congrArg avgSign (funext fun e => congrArg Real.cos ?_)
      simp only [lin, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [avg_cons, h, h, Fin.prod_univ_succ, mul_one, mul_neg_one, ← sub_eq_add_neg, Real.cos_add,
      Real.cos_sub]
    ring

theorem avg_four : ∀ (N : ℕ) (c : Fin N → ℝ),
    avgSign (fun e => lin c e ^ 2) = ∑ j, c j ^ 2 ∧
      avgSign (fun e => lin c e ^ 4) ≤ 3 * (∑ j, c j ^ 2) ^ 2
  | 0, c => by simp [avgSign, lin]
  | N + 1, c => by
    obtain ⟨h2, h4⟩ := avg_four N (others c 0)
    have hs : ∑ j, c j ^ 2 = c 0 ^ 2 + ∑ j, others c 0 j ^ 2 := by
      simp [Fin.sum_univ_succ, others]
    have e2 : avgSign (fun e => lin c e ^ 2) = c 0 ^ 2 + ∑ j, others c 0 j ^ 2 := by
      rw [avg_one c fun z => z ^ 2, ← h2, ← Key.avgSign_const (N := N) (c 0 ^ 2), ← avg_add]
      congr 1
      funext e
      ring
    have e4 : avgSign (fun e => lin c e ^ 4) = c 0 ^ 4 + (6 * c 0 ^ 2 * (∑ j, others c 0 j ^ 2)
        + avgSign fun e => lin (others c 0) e ^ 4) := by
      rw [avg_one c fun z => z ^ 4, ← h2, ← Key.avgSign_const (N := N) (c 0 ^ 4),
        ← Key.avgSign_const_mul, ← avg_add, ← avg_add]
      congr 1
      funext e
      ring
    refine ⟨by rw [e2, hs], ?_⟩
    rw [e4, hs]
    nlinarith [sq_nonneg (c 0 ^ 2)]

theorem avg_abs_le (c : Fin N → ℝ) {s : ℝ} (hs : 0 < s) (h : s ^ 2 = ∑ j, c j ^ 2) :
    avgSign (fun e => |lin c e|) ≤ s := by
  have h1 : avgSign (fun e => |lin c e|) ≤ avgSign fun e => 1 / (2 * s) * lin c e ^ 2 + s / 2 := by
    refine Key.avgSign_mono fun e => ?_
    rw [← sq_abs (lin c e)]
    have : 1 / (2 * s) * |lin c e| ^ 2 + s / 2 - |lin c e| = (|lin c e| - s) ^ 2 / (2 * s) := by
      field_simp
      ring
    have h2 : 0 ≤ (|lin c e| - s) ^ 2 / (2 * s) := by positivity
    linarith
  rw [avg_add, Key.avgSign_const_mul, Key.avgSign_const, (avg_four N c).1, ← h] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

/-! ### Distribution functions -/

theorem GG_le_one (c : Fin N → ℝ) (t : ℝ) : GG c t ≤ 1 := measureReal_le_one

theorem GG_nonneg (c : Fin N → ℝ) (t : ℝ) : 0 ≤ GG c t := measureReal_nonneg

theorem GG_mono (c : Fin N → ℝ) {t t' : ℝ} (h : t ≤ t') : GG c t ≤ GG c t' :=
  measureReal_mono fun _ hu => lt_of_lt_of_le hu h

theorem GG_eq {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (t : ℝ) :
    GG c t = (cube (m + 1)).real {u | |lin c u| ≤ t} := by
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [Key.null_lin_eq hc t, Key.null_lin_eq hc (-t)] with u h1 h2
  refine ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h fun h3 => ?_⟩
  rcases eq_or_eq_neg_of_abs_eq h3 with h4 | h4
  · exact h1 h4
  · exact h2 h4

/-- `P (|Z_{B ∖ i}| < b i) = 2 * b i * M`. -/
theorem GG_others {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (i : Fin (m + 2)) :
    GG (others b i) (b i) = 2 * b i * dens b 0 := by
  rw [GG_eq (others_pos hb i), dens_eq (Nat.le_add_left 1 m) hb i 0]
  have := hb i
  simp only [zero_sub, abs_neg]
  field_simp

theorem dens_le_inv {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (x : ℝ) : dens b x ≤ 1 / (2 * b 0) :=
  div_le_div_of_nonneg_right measureReal_le_one (by have := hb 0; positivity)

theorem GG_le_div {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) {t : ℝ} (ht : 0 ≤ t) :
    GG c t ≤ t / c 0 := by
  have h0 := hc 0
  rw [GG_eq hc, Key.prob_abs hc]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (-t) t) (f := dens c)
    (C := 1 / (2 * c 0)) (by simp) fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dens_nonneg hc x)]
      exact dens_le_inv hc x
  rw [Real.volume_real_Icc_of_le (by linarith)] at h
  refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
  field_simp
  ring

/-- The density at `t` in terms of the distribution of the others. -/
theorem dens_shift {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) {t : ℝ} :
    4 * b 0 * dens b t ≤ 1 + GG (others b 0) (b 0 - |t|) := by
  have h0 := hb 0
  set A : Set (Fin (m + 1) → ℝ) := {u | |t - lin (others b 0) u| ≤ b 0} with hA
  set B : Set (Fin (m + 1) → ℝ) := {u | |-t - lin (others b 0) u| ≤ b 0} with hB
  have hBm : MeasurableSet B :=
    measurableSet_le (measurable_const.sub (Key.measurable_lin _)).abs measurable_const
  have eA : dens b t = (cube (m + 1)).real A / (2 * b 0) := rfl
  have eB : dens b t = (cube (m + 1)).real B / (2 * b 0) := by rw [← dens_neg hb]; rfl
  have h1 := measureReal_union_add_inter (μ := cube (m + 1)) (s := A) hBm
  have h2 : (cube (m + 1)).real (A ∪ B) ≤ 1 := measureReal_le_one
  have h3 : (cube (m + 1)).real (A ∩ B) ≤ GG (others b 0) (b 0 - |t|) := by
    rw [GG_eq (others_pos hb 0)]
    refine measureReal_mono fun u hu => ?_
    have h4 := abs_le.1 (show |t - lin (others b 0) u| ≤ b 0 from hu.1)
    have h5 := abs_le.1 (show |-t - lin (others b 0) u| ≤ b 0 from hu.2)
    show |lin (others b 0) u| ≤ b 0 - |t|
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, abs_le] <;> constructor <;> linarith
  have h6 : 4 * b 0 * dens b t = (cube (m + 1)).real A + (cube (m + 1)).real B := by
    have : 4 * b 0 * dens b t = 2 * b 0 * dens b t + 2 * b 0 * dens b t := by ring
    rw [this]
    nth_rewrite 1 [eA]
    rw [eB]
    field_simp
  linarith

/-! ### The rows of `Fc` -/

/-- The `i`-th row of `Fc b`. -/
noncomputable def T (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  avgSign fun e => if |lin (others b i) e| < b i then GG (others b i) |lin (others b i) e| else 0

theorem PC_eq (c : Fin N → ℝ) {e : Fin N → ℝ} (he : ∀ j, e j = 1 ∨ e j = -1) :
    PC (fun j => c j * e j) = GG c |lin c e| := by
  have hm : MeasurableSet {u : Fin N → ℝ | |lin c u| < |lin c e|} :=
    measurableSet_lt (Key.measurable_lin c).abs measurable_const
  unfold GG PC
  rw [← ContinuousModel.real_flip he hm]
  simp only [← ContinuousModel.lin_flip]
  rfl

theorem Fc_eq_T (b : Fin (m + 1) → ℝ) : Fc b = ∑ i, T b i := by
  refine sum_congr rfl fun i _ => ContinuousModel.avgSign_congr fun e he => ?_
  rw [PC_eq _ he]

theorem T_le {b : Fin (m + 2) → ℝ} (hb : Generic b) (i : Fin (m + 2)) :
    T b i ≤ 2 * dens b 0 * avgSign fun e => b i * e i * sn (lin b e) := by
  have hbi := hb.1 i
  have h1 : T b i ≤ avgSign fun e =>
      2 * dens b 0 * (b i * if |lin (others b i) e| < b i then 1 else 0) := by
    refine Key.avgSign_mono fun e => ?_
    split_ifs with h
    · refine (GG_mono _ h.le).trans (le_of_eq ?_)
      rw [GG_others hb.1 i]
      ring
    · simp
  rw [Key.avgSign_const_mul] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  rw [ContinuousModel.avgSign_succ i fun e => b i * e i * sn (lin b e)]
  simp only [Fin.insertNth_apply_same, Key.lin_insertNth]
  rw [← avg_add, div_eq_mul_inv, mul_comm, ← Key.avgSign_const_mul]
  refine ContinuousModel.avgSign_congr fun e he => ?_
  obtain ⟨-, h2, h3⟩ := ContinuousModel.others_facts (Nat.le_add_left 1 m) hb i e he
  set L := lin (others b i) e
  rcases lt_or_ge |L| (b i) with h | h
  · have h4 := abs_lt.1 h
    rw [ite_eq_left h, sn_of_nonneg (by linarith), sn_of_neg (by linarith)]
    ring
  · rw [ite_eq_right (not_lt.2 h)]
    rcases le_abs.1 h with h4 | h4
    · rw [sn_of_nonneg (by linarith), sn_of_nonneg (by linarith)]
      ring
    · have h5 : L < -b i := lt_of_le_of_ne (by linarith) h3
      rw [sn_of_neg (by linarith), sn_of_neg (by linarith)]
      ring

theorem sn_neg {z : ℝ} (h : z ≠ 0) : sn (-z) = -sn z := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [sn_of_neg h, sn_of_nonneg (by linarith)]
    ring
  · rw [sn_of_nonneg h.le, sn_of_neg (by linarith)]

theorem row_core {G0 G1 : ℝ → ℝ} {a β M x : ℝ} (hβ : 0 < β) (h : β ≤ a) (hx : 0 ≤ x)
    (h1 : x ≠ a - β) (h2 : x ≠ a + β) :
    ((if β + x < a then G0 (β + x) else 0) + (if |β - x| < a then G0 |β - x| else 0)) / 2
      + ((if a + x < β then G1 (a + x) else 0) + (if |a - x| < β then G1 |a - x| else 0)) / 2
      + 2 * M * ((x * sn (a + β + x) + x * sn (a - β + x) + x * sn (-a + β + x)
        + x * sn (-a - β + x)) / 4)
      = if x ≤ a - β then (G0 (β + x) + G0 |β - x|) / 2
        else if x ≤ a + β then (G0 |β - x| + G1 |a - x|) / 2 + M * x else 2 * M * x := by
  rw [ite_eq_right (show ¬a + x < β by linarith), sn_of_nonneg (show 0 ≤ a + β + x by linarith),
    sn_of_nonneg (show 0 ≤ a - β + x by linarith)]
  rcases lt_or_gt_of_ne h1 with h3 | h3
  · rw [ite_eq_left (show β + x < a by linarith), ite_eq_left (abs_lt.2 ⟨by linarith, by linarith⟩),
      ite_eq_right (not_lt.2 (le_abs.2 (Or.inl (by linarith)))), sn_of_neg (by linarith),
      sn_of_neg (by linarith), ite_eq_left h3.le]
    ring
  · rw [ite_eq_right (show ¬β + x < a by linarith), sn_of_nonneg (show 0 ≤ -a + β + x by linarith),
      ite_eq_right (not_le.2 h3)]
    rcases lt_or_gt_of_ne h2 with h4 | h4
    · rw [ite_eq_left (abs_lt.2 ⟨by linarith, by linarith⟩),
        ite_eq_left (abs_lt.2 ⟨by linarith, by linarith⟩),
        sn_of_neg (by linarith), ite_eq_left h4.le]
      ring
    · rw [ite_eq_right (not_lt.2 (le_abs.2 (Or.inr (by linarith)))),
        ite_eq_right (not_lt.2 (le_abs.2 (Or.inr (by linarith)))), sn_of_nonneg (by linarith),
        ite_eq_right (not_le.2 h4)]
      ring

theorem row_eq {G0 G1 : ℝ → ℝ} {a β M S : ℝ} (hβ : 0 < β) (h : β ≤ a)
    (h1 : a + β + S ≠ 0) (h2 : a - β + S ≠ 0) (h3 : -a + β + S ≠ 0) (h4 : -a - β + S ≠ 0) :
    ((if |β + S| < a then G0 |β + S| else 0) + (if |-β + S| < a then G0 |-β + S| else 0)) / 2
      + ((if |a + S| < β then G1 |a + S| else 0) + (if |-a + S| < β then G1 |-a + S| else 0)) / 2
      + 2 * M * ((S * sn (a + β + S) + S * sn (a - β + S) + S * sn (-a + β + S)
        + S * sn (-a - β + S)) / 4)
      = if |S| ≤ a - β then (G0 (β + |S|) + G0 (|β - (|S|)|)) / 2
        else if |S| ≤ a + β then (G0 (|β - (|S|)|) + G1 (|a - (|S|)|)) / 2 + M * |S|
          else 2 * M * |S| := by
  rcases le_total 0 S with hS | hS
  · have e1 : |-β + S| = |β - S| := by
      rw [← abs_neg]
      congr 1
      ring
    have e2 : |-a + S| = |a - S| := by
      rw [← abs_neg]
      congr 1
      ring
    have e3 : |β + S| = β + S := abs_of_nonneg (by linarith)
    have e4 : |a + S| = a + S := abs_of_nonneg (by linarith)
    have n1 : S ≠ a - β := fun h => h3 (by linarith)
    have n2 : S ≠ a + β := fun h => h4 (by linarith)
    rw [abs_of_nonneg hS, e1, e2, e3, e4]
    exact row_core hβ h hS n1 n2
  · obtain ⟨x, rfl⟩ : ∃ x, S = -x := ⟨-S, by ring⟩
    have hx : 0 ≤ x := by linarith
    have e1 : |-β + -x| = β + x := by
      rw [← abs_neg, abs_of_nonneg (by linarith)]
      ring
    have e2 : |-a + -x| = a + x := by
      rw [← abs_neg, abs_of_nonneg (by linarith)]
      ring
    have n1 : x ≠ a - β := fun h => h2 (by linarith)
    have n2 : x ≠ a + β := fun h => h1 (by linarith)
    have s1 : sn (a + β + -x) = -sn (-a - β + x) := by
      rw [← sn_neg fun h => h1 (by linarith)]
      congr 1
      ring
    have s2 : sn (a - β + -x) = -sn (-a + β + x) := by
      rw [← sn_neg fun h => h2 (by linarith)]
      congr 1
      ring
    have s3 : sn (-a + β + -x) = -sn (a - β + x) := by
      rw [← sn_neg fun h => h3 (by linarith)]
      congr 1
      ring
    have s4 : sn (-a - β + -x) = -sn (a + β + x) := by
      rw [← sn_neg fun h => h4 (by linarith)]
      congr 1
      ring
    rw [abs_neg, abs_of_nonneg hx, ← row_core hβ h hx n1 n2, e1, e2, s1, s2, s3, s4,
      ← sub_eq_add_neg, ← sub_eq_add_neg]
    ring

/-- No signed sum vanishes. -/
theorem ne_two {b : Fin (m + 2) → ℝ} (hb : Generic b) {x y : ℝ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) {e : Fin m → ℝ} (he : ∀ j, e j = 1 ∨ e j = -1) :
    b 0 * x + (b 1 * y + lin (small b) e) ≠ 0 := by
  rw [← lin_cons_two]
  refine ContinuousModel.lin_ne_zero hb _ ?_ ⟨0, ?_⟩
  · refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_)
    · rcases hx with h | h <;> simp [h]
    · rcases hy with h | h <;> simp [h]
    · rcases he j with h | h <;> simp [h]
  · rcases hx with h | h <;> simp [h]

end Rows

open Rows

/-- The mean number of passages after the last kick is at most the mean of `RR b |Σ_D|`. -/
theorem Fc_le {b : Fin (m + 2) → ℝ} (hb : Generic b) (hanti : Antitone b) :
    Fc b ≤ avgSign fun e => RR b |lin (small b) e| := by
  have h01 : b 1 ≤ b 0 := hanti (Fin.zero_le _)
  have hrest : ∑ j : Fin m, T b j.succ.succ ≤ 2 * dens b 0 *
      avgSign fun e : Fin (m + 2) → ℝ => lin (small b) (fun j => e j.succ.succ) * sn (lin b e) := by
    refine (sum_le_sum fun j _ => T_le hb j.succ.succ).trans (le_of_eq ?_)
    rw [← mul_sum, ← avg_sum]
    congr 2
    funext e
    simp only [lin, sum_mul, small_apply]
  have h0 : T b 0 = _ := avg_one (others b 0) fun z => if |z| < b 0 then GG (others b 0) |z| else 0
  have h1 : T b 1 = _ := avg_one (others b 1) fun z => if |z| < b 1 then GG (others b 1) |z| else 0
  rw [others_zero_zero] at h0
  rw [others_one_zero, others_one_small] at h1
  rw [avg_two b fun z e => lin (small b) e * sn z] at hrest
  calc Fc b = T b 0 + T b 1 + ∑ j : Fin m, T b j.succ.succ := by
        rw [Fc_eq_T, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
        ring
    _ ≤ T b 0 + T b 1 + _ := add_le_add le_rfl hrest
    _ = _ := by
        rw [h0, h1, ← Key.avgSign_const_mul, ← avg_add, ← avg_add]
        refine ContinuousModel.avgSign_congr fun e he => ?_
        have n1 : b 0 + b 1 + lin (small b) e ≠ 0 := fun h =>
          ne_two hb (Or.inl rfl) (Or.inl rfl) he (by linarith)
        have n2 : b 0 - b 1 + lin (small b) e ≠ 0 := fun h =>
          ne_two hb (Or.inl rfl) (Or.inr rfl) he (by linarith)
        have n3 : -b 0 + b 1 + lin (small b) e ≠ 0 := fun h =>
          ne_two hb (Or.inr rfl) (Or.inl rfl) he (by linarith)
        have n4 : -b 0 - b 1 + lin (small b) e ≠ 0 := fun h =>
          ne_two hb (Or.inr rfl) (Or.inr rfl) he (by linarith)
        exact row_eq (hb.1 1) h01 n1 n2 n3 n4

/-- `JJ b` is the mean of `jj b |Σ_D|`. The hypothesis `b 1 ≤ b 0` is needed: for the magnitudes `1, 3, 1`
the left side is larger by `2 * dens b 1`. -/
theorem JJ_eq {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (h : b 1 ≤ b 0) :
    JJ b = avgSign fun e => jj b |lin (small b) e| := by
  have h1 := hb 1
  unfold JJ
  rw [avg_one (others b 0) fun z => max (z - b 0) 0 * dens b (z - b 0), others_zero_zero, avg_symm,
    ← Key.avgSign_const_mul]
  refine congrArg avgSign (funext fun e => ?_)
  have hS : lin (others (others b 0) 0) (-e) = -lin (small b) e := Key.lin_neg _ _
  have hS' : lin (others (others b 0) 0) e = lin (small b) e := rfl
  simp only [hS, hS', jj]
  generalize lin (small b) e = S
  have z1 : ∀ x : ℝ, 0 ≤ x → max (b 1 + -x - b 0) 0 = 0 := fun x hx => max_eq_right (by linarith)
  have z2 : ∀ x : ℝ, 0 ≤ x → max (-b 1 + -x - b 0) 0 = 0 := fun x hx => max_eq_right (by linarith)
  have e1 : ∀ x : ℝ, b 1 + x - b 0 = x - (b 0 - b 1) := fun x => by ring
  have e2 : ∀ x : ℝ, -b 1 + x - b 0 = x - (b 0 + b 1) := fun x => by ring
  rcases le_total 0 S with hS | hS
  · rw [abs_of_nonneg hS, z1 S hS, z2 S hS, e1 S, e2 S]
    ring
  · obtain ⟨x, rfl⟩ : ∃ x, S = -x := ⟨-S, by ring⟩
    have hx : 0 ≤ x := by linarith
    rw [abs_neg, abs_of_nonneg hx, neg_neg, z1 x hx, z2 x hx, e1 x, e2 x]
    ring

/-- A simpler upper bound for `RR`. -/
theorem RR_le {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (h : b 1 ≤ b 0) {x : ℝ} (hx : 0 ≤ x) :
    RR b x ≤ dens b 0 * (max x (b 0 - b 1) + max x (b 0 + b 1)) := by
  have h1 := hb 1
  have g0 : ∀ t, t ≤ b 0 → GG (others b 0) t ≤ 2 * b 0 * dens b 0 := fun t ht =>
    (GG_mono _ ht).trans (GG_others hb 0).le
  have g1 : ∀ t, t ≤ b 1 → GG (others b 1) t ≤ 2 * b 1 * dens b 0 := fun t ht =>
    (GG_mono _ ht).trans (GG_others hb 1).le
  unfold RR
  split_ifs with h2 h3
  · rw [max_eq_right h2, max_eq_right (by linarith)]
    have := g0 (b 1 + x) (by linarith)
    have := g0 |b 1 - x| (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  · rw [max_eq_left (by linarith), max_eq_right h3]
    have := g0 |b 1 - x| (abs_le.2 ⟨by linarith, by linarith⟩)
    have := g1 |b 0 - x| (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith

/-- The mean of the bound in `RR_le`. -/
theorem mean_max {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (h : b 1 ≤ b 0) :
    avgSign (fun e => max |lin (small b) e| (b 0 - b 1) + max |lin (small b) e| (b 0 + b 1))
      = 2 * avgSign fun e => |lin b e| := by
  have h1 := hb 1
  rw [avg_two b fun z _ => |z|, ← Key.avgSign_const_mul]
  refine congrArg avgSign (funext fun e => ?_)
  generalize lin (small b) e = S
  have key : ∀ t : ℝ, 0 ≤ t → |t + S| + |-t + S| = 2 * max |S| t := by
    intro t ht
    rcases abs_cases (t + S) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (-t + S) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rcases abs_cases S with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
      rcases max_cases |S| t with ⟨e4, _⟩ | ⟨e4, _⟩ <;> linarith
  have k1 := key (b 0 + b 1) (by linarith)
  have k2 := key (b 0 - b 1) (by linarith)
  rw [show -(b 0 + b 1) + S = -b 0 - b 1 + S by ring] at k1
  rw [show -(b 0 - b 1) + S = -b 0 + b 1 + S by ring] at k2
  linarith

/-- The mean of `cos (ω * |Σ|)` is a product. -/
theorem mean_cos (c : Fin N → ℝ) (ω : ℝ) :
    avgSign (fun e => Real.cos (ω * |lin c e|)) = ∏ j, Real.cos (ω * c j) := by
  have h := avg_cos_add c ω 0
  simp only [zero_add, Real.cos_zero, one_mul] at h
  rw [← h]
  refine congrArg avgSign (funext fun e => ?_)
  rcases abs_choice (lin c e) with h | h <;> rw [h]
  rw [mul_neg, Real.cos_neg]

theorem cos_nonneg (c : Fin N → ℝ) (ω : ℝ) (h : ∀ j, 0 ≤ ω * c j ∧ ω * c j ≤ Real.pi / 2) :
    0 ≤ avgSign fun e => Real.cos (ω * |lin c e|) := by
  rw [mean_cos]
  exact prod_nonneg fun j _ =>
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(h j).1, Real.pi_pos], (h j).2⟩

theorem mean_sq (c : Fin N → ℝ) : avgSign (fun e => lin c e ^ 2) = ∑ j, c j ^ 2 := (avg_four N c).1

theorem mean_pow_four (c : Fin N → ℝ) : avgSign (fun e => lin c e ^ 4) ≤ 3 * (∑ j, c j ^ 2) ^ 2 :=
  (avg_four N c).2

/-- From a pointwise bound to the mean. -/
theorem Fc_JJ_le {b : Fin (m + 2) → ℝ} (hb : Generic b) (hanti : Antitone b) {F : ℝ → ℝ}
    (h : ∀ x, 0 ≤ x → RR b x + 9 / 10 * jj b x ≤ F x) :
    Fc b + 9 / 10 * JJ b ≤ avgSign fun e => F |lin (small b) e| := by
  have h1 := Fc_le hb hanti
  rw [JJ_eq hb.1 (hanti (Fin.zero_le _)), ← Key.avgSign_const_mul]
  refine (add_le_add h1 le_rfl).trans ?_
  rw [← avg_add]
  exact Key.avgSign_mono fun e => h _ (abs_nonneg _)

/-- A comparison function that works for all `x` proves the main inequality. -/
theorem main_of_pointwise {b : Fin (m + 3) → ℝ} (hb : Generic b) (hanti : Antitone b) {c d ω : ℝ}
    (hd : 0 ≤ d) (hω : 0 ≤ ω) (hω2 : ω * b 2 ≤ Real.pi / 2)
    (h : ∀ x, 0 ≤ x → RR b x - 1 + 9 / 10 * (jj b x - qq b) + d * Real.cos (ω * x)
      - c * (x ^ 2 - ∑ j, small b j ^ 2) ≤ 0) :
    Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b := by
  have h1 := Fc_JJ_le hb hanti (F := fun x => (1 + 9 / 10 * qq b - c * ∑ j, small b j ^ 2)
    + (-d * Real.cos (ω * x) + c * x ^ 2)) fun x hx => by linarith [h x hx]
  rw [avg_add, Key.avgSign_const, avg_add, Key.avgSign_const_mul, Key.avgSign_const_mul] at h1
  simp only [sq_abs] at h1
  rw [mean_sq] at h1
  have h2 := cos_nonneg (small b) ω fun j => by
    rw [small_apply]
    refine ⟨mul_nonneg hω (hb.1 _).le, (mul_le_mul_of_nonneg_left (hanti ?_) hω).trans hω2⟩
    rw [Fin.le_def]
    simp only [Fin.val_succ]
    have h2 : ((2 : Fin (m + 3)) : ℕ) = 2 :=
      Nat.mod_eq_of_lt (a := 2) (b := m + 3) (by omega)
    omega
  nlinarith [mul_nonneg hd h2]

/-- The same with the simpler upper bound of `RR_le`. -/
theorem main_of_pointwise' {b : Fin (m + 3) → ℝ} (hb : Generic b) (hanti : Antitone b) {c d ω : ℝ}
    (hd : 0 ≤ d) (hω : 0 ≤ ω) (hω2 : ω * b 2 ≤ Real.pi / 2)
    (h : ∀ x, 0 ≤ x → dens b 0 * (max x (b 0 - b 1) + max x (b 0 + b 1)) - 1
      + 9 / 10 * (jj b x - qq b) + d * Real.cos (ω * x) - c * (x ^ 2 - ∑ j, small b j ^ 2) ≤ 0) :
    Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b :=
  main_of_pointwise (c := c) hb hanti hd hω hω2 fun x hx => by
    have h1 := RR_le hb.1 (hanti (Fin.zero_le _)) hx
    have h2 := h x hx
    linarith

/-! ### Scaling -/

section Scale

variable {r : ℝ}

namespace Rows

theorem lin_scale (r : ℝ) (c u : Fin N → ℝ) : lin (fun j => r * c j) u = r * lin c u := by
  simp [lin, mul_sum, mul_assoc]

theorem abs_scale_lt (hr : 0 < r) (x y : ℝ) : |r * x| < r * y ↔ |x| < y := by
  rw [abs_mul, abs_of_pos hr]
  exact ⟨fun h => lt_of_mul_lt_mul_left h hr.le, fun h => mul_lt_mul_of_pos_left h hr⟩

theorem GG_scale (hr : 0 < r) (c : Fin N → ℝ) (t : ℝ) : GG (fun j => r * c j) (r * t) = GG c t := by
  unfold GG
  simp only [lin_scale, abs_scale_lt hr]

theorem others_scale (r : ℝ) (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    others (fun j => r * b j) i = fun j => r * others b i j := rfl

theorem small_scale (r : ℝ) (b : Fin (m + 2) → ℝ) :
    small (fun j => r * b j) = fun j => r * small b j := rfl

theorem dens_scale (hr : 0 < r) (b : Fin (m + 1) → ℝ) (x : ℝ) :
    dens (fun j => r * b j) (r * x) = dens b x / r := by
  unfold dens
  have h : ∀ u, |r * x - lin (others (fun j => r * b j) 0) u| ≤ r * b 0
      ↔ |x - lin (others b 0) u| ≤ b 0 := fun u => by
    rw [others_scale, lin_scale, ← mul_sub, abs_mul, abs_of_pos hr]
    exact ⟨fun h => le_of_mul_le_mul_left h hr, fun h => mul_le_mul_of_nonneg_left h hr.le⟩
  simp only [h]
  rw [div_div]
  congr 1
  ring

end Rows

theorem Fc_scale (hr : 0 < r) (b : Fin (m + 1) → ℝ) : Fc (fun j => r * b j) = Fc b := by
  rw [Fc_eq_T, Fc_eq_T]
  refine sum_congr rfl fun i _ => congrArg avgSign (funext fun e => ?_)
  simp only [others_scale, lin_scale, abs_scale_lt hr]
  rw [abs_mul, abs_of_pos hr, GG_scale hr]

theorem JJ_scale (hr : 0 < r) (b : Fin (m + 2) → ℝ) : JJ (fun j => r * b j) = JJ b := by
  unfold JJ
  refine congrArg (8 * ·) (congrArg avgSign (funext fun e => ?_))
  simp only [others_scale, lin_scale]
  have h : max (r * (lin (others b 0) e - b 0)) 0 = r * max (lin (others b 0) e - b 0) 0 := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
  rw [← mul_sub, dens_scale hr, h]
  field_simp

theorem qq_scale (hr : 0 < r) (b : Fin (m + 2) → ℝ) : qq (fun j => r * b j) = qq b := by
  unfold qq
  simp only [small_scale, lin_scale, abs_mul, abs_of_pos hr, mul_div_mul_left _ _ hr.ne']

theorem Generic.scale {b : Fin N → ℝ} (hb : Generic b) (hr : 0 < r) : Generic fun j => r * b j := by
  refine ⟨fun j => mul_pos hr (hb.1 j), fun c hc => ?_⟩
  have h : ∑ j, (c j : ℝ) * (r * b j) = r * ∑ j, (c j : ℝ) * b j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h]
  exact mul_ne_zero hr.ne' (hb.2 c hc)

theorem antitone_scale {b : Fin N → ℝ} (hb : Antitone b) (hr : 0 < r) :
    Antitone fun j => r * b j := fun _ _ h => mul_le_mul_of_nonneg_left (hb h) hr.le

theorem main_scale (hr : 0 < r) {b : Fin (m + 2) → ℝ}
    (h : Fc (fun j => r * b j) + 9 / 10 * JJ (fun j => r * b j)
      ≤ 1 + 9 / 10 * qq fun j => r * b j) : Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b := by
  rwa [Fc_scale hr, JJ_scale hr, qq_scale hr] at h

end Scale

/-! ### Bounds for `qq` -/

namespace Rows

theorem integrable_comp (c : Fin N → ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable (fun u => F (lin c u)) (cube N) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-∑ j, |c j|) (∑ j, |c j|)) hF.continuousOn
  refine Integrable.of_bound (hF.measurable.comp (Key.measurable_lin c)).aestronglyMeasurable C ?_
  filter_upwards [Key.ae_cube N] with u hu
  refine hC _ (abs_le.1 ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu j)

theorem integral_tent : ∫ x : ℝ, max (1 - |x|) 0 = 1 := by
  rw [integral_comp_abs (f := fun x => max (1 - x) 0)]
  have h1 : ∫ x in Set.Ioi (0 : ℝ), max (1 - x) 0 = ∫ x in Set.Ioc (0 : ℝ) 1, max (1 - x) 0 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx => hx.1) fun x hx => max_eq_right ?_
    by_contra h
    exact hx.2 ⟨hx.1, by linarith⟩
  have h2 : ∫ x in Set.Ioc (0 : ℝ) 1, max (1 - x) 0 = ∫ x in Set.Ioc (0 : ℝ) 1, (1 - x) :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx => max_eq_left (by linarith [hx.2])
  rw [h1, h2, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (by simp) (by simp)]
  norm_num

theorem qq_one {b : Fin (m + 2) → ℝ} (h1 : b 1 = 1) :
    qq b = ∫ u, min |lin (small b) u| 1 ∂cube m := by
  simp only [qq, h1, div_one]

/-- Good for small `s`. -/
theorem qq_ge_first {b : Fin (m + 3) → ℝ} (h1 : b 1 = 1) (W : WFacts (small b)) :
    0.45 * √(∑ j, small b j ^ 2) - 9 / 256 * √(∑ j, small b j ^ 2) ^ 4 ≤ qq b := by
  have i1 : Integrable (fun u => |lin (small b) u|) (cube (m + 1)) :=
    integrable_comp (small b) (F := fun z => |z|) (by fun_prop)
  have i2 : Integrable (fun u => 27 / 256 * lin (small b) u ^ 4) (cube (m + 1)) :=
    integrable_comp (small b) (F := fun z => 27 / 256 * z ^ 4) (by fun_prop)
  have i3 : Integrable (fun u => min |lin (small b) u| 1) (cube (m + 1)) :=
    integrable_comp (small b) (F := fun z => min |z| 1) (by fun_prop)
  have h := integral_mono (i1.sub i2) i3 fun u => by
    show |lin (small b) u| - 27 / 256 * lin (small b) u ^ 4 ≤ min |lin (small b) u| 1
    generalize lin (small b) u = z
    have hz : z ^ 4 = |z| ^ 4 := (Even.pow_abs (by decide) z).symm
    rw [hz]
    have h0 := abs_nonneg z
    refine le_min ?_ ?_
    · have : 0 ≤ |z| ^ 4 := by positivity
      linarith
    · have h2 : 0 ≤ (3 * |z| - 4) ^ 2 * (3 * |z| ^ 2 + 8 * |z| + 16) := by positivity
      nlinarith
  have h' : ∫ u, (|lin (small b) u| - 27 / 256 * lin (small b) u ^ 4) ∂cube (m + 1) ≤ qq b := by
    rw [qq_one h1]
    exact h
  rw [integral_sub i1 i2, integral_const_mul] at h'
  linarith [W.W1, W.W4]

/-- Good for large `s`. -/
theorem qq_ge_dens {b : Fin (m + 3) → ℝ} (hb : ∀ j, 0 < b j) (h1 : b 1 = 1) {K₀ : ℝ}
    (W : ∀ x, dens (small b) x * √(∑ j, small b j ^ 2) ≤ K₀) (hs : 0 < √(∑ j, small b j ^ 2)) :
    1 - K₀ / √(∑ j, small b j ^ 2) ≤ qq b := by
  have hc : ∀ j, 0 < small b j := fun j => hb _
  set K := K₀ / √(∑ j, small b j ^ 2) with hK
  have i1 : Integrable (fun u => max (1 - |lin (small b) u|) 0) (cube (m + 1)) :=
    integrable_comp (small b) (F := fun z => max (1 - |z|) 0) (by fun_prop)
  have h2 : qq b = 1 - ∫ u, max (1 - |lin (small b) u|) 0 ∂cube (m + 1) := by
    have h3 : ∀ z : ℝ, min |z| 1 = 1 - max (1 - |z|) 0 := fun z => by
      rcases le_total |z| 1 with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right h, max_eq_right (by linarith)]
        ring
    rw [qq_one h1]
    simp only [h3]
    rw [integral_sub (integrable_const _) i1]
    simp
  have hF : Continuous fun z : ℝ => max (1 - |z|) 0 := by fun_prop
  have hi : Integrable fun z : ℝ => max (1 - |z|) 0 := by
    by_contra h
    have := integral_undef h
    rw [integral_tent] at this
    exact one_ne_zero this
  have h4 : ∫ u, max (1 - |lin (small b) u|) 0 ∂cube (m + 1) ≤ K := by
    rw [Key.integral_lin hc (F := fun z => max (1 - |z|) 0) hF.measurable]
    calc ∫ x, dens (small b) x * max (1 - |x|) 0 ≤ ∫ x : ℝ, K * max (1 - |x|) 0 := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun x => mul_nonneg (dens_nonneg hc x) (le_max_right _ _))
            (hi.const_mul K) (ae_of_all _ fun x => ?_)
          refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
          rw [hK, le_div_iff₀ hs]
          exact W x
      _ = K := by rw [integral_const_mul, integral_tent, mul_one]
  linarith

theorem qq_ge_second {b : Fin (m + 3) → ℝ} (hb : ∀ j, 0 < b j) (h1 : b 1 = 1)
    (W : WFacts (small b)) (hs : 0 < √(∑ j, small b j ^ 2)) :
    1 - 0.7693 / √(∑ j, small b j ^ 2) ≤ qq b :=
  qq_ge_dens hb h1 W.W5 hs

/-! ### Pointwise bounds -/

theorem dens_max {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (x : ℝ) : dens b x ≤ dens b 0 :=
  (Key.su_dens hb).le_of_abs_le (by simp)

theorem jj_le {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (x : ℝ) :
    jj b x ≤ 2 * (dens b 0 * (max (x - (b 0 - b 1)) 0 + max (x - (b 0 + b 1)) 0)) := by
  unfold jj
  have h1 := mul_le_mul_of_nonneg_left (dens_max hb (x - (b 0 - b 1)))
    (le_max_right (x - (b 0 - b 1)) 0)
  have h2 := mul_le_mul_of_nonneg_left (dens_max hb (x - (b 0 + b 1)))
    (le_max_right (x - (b 0 + b 1)) 0)
  linarith

theorem dens_zero_mul {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) : dens b 0 * (2 * b 0) ≤ 1 := by
  have h0 := hb 0
  have h := dens_le_inv hb 0
  rwa [le_div_iff₀ (by positivity)] at h

theorem row_small {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (h1 : b 1 = 1) (ha : 1 ≤ b 0) {x : ℝ}
    (hx : 0 ≤ x) :
    RR b x + 9 / 10 * jj b x ≤ 1 + (2 / 5 * x + (-(9 / 20) * x ^ 2 + 3 * x ^ 4)) := by
  have hM := dens_zero_mul hb
  have hM0 := dens_nonneg hb 0
  have h0 := hb 0
  have hx4 : 0 ≤ x ^ 4 := by positivity
  rcases le_total x 1 with h | h
  · have hR : RR b x ≤ 1 - x / 2 := by
      have g0 := GG_le_div (others_pos hb 0) (abs_nonneg (1 - x))
      have g1 := GG_le_div (others_pos hb 1) (abs_nonneg (b 0 - x))
      rw [others_zero_zero, h1, div_one, abs_of_nonneg (by linarith : 0 ≤ 1 - x)] at g0
      rw [others_one_zero, abs_of_nonneg (by linarith : 0 ≤ b 0 - x), sub_div, div_self h0.ne'] at g1
      have g2 : dens b 0 * x ≤ x / b 0 / 2 := by
        rw [div_div, le_div_iff₀ (by positivity)]
        nlinarith
      have g3 := GG_le_one (others b 0) (1 + x)
      unfold RR
      rw [h1, abs_of_nonneg (by linarith : 0 ≤ 1 - x), abs_of_nonneg (by linarith : 0 ≤ b 0 - x)]
      split_ifs with h2 h3
      · linarith
      · linarith
      · exact absurd (by linarith) h3
    have hj : jj b x ≤ x - x ^ 2 / 2 := by
      unfold jj
      rw [h1, max_eq_right (by linarith : x - (b 0 + 1) ≤ 0), zero_mul, add_zero]
      rcases le_total x (b 0 - 1) with h2 | h2
      · rw [max_eq_right (by linarith), zero_mul, mul_zero]
        nlinarith
      · rw [max_eq_left (by linarith)]
        have hd := dens_shift hb (t := x - (b 0 - 1))
        have g := GG_le_div (others_pos hb 0) (t := b 0 - |x - (b 0 - 1)|)
          (by rw [abs_of_nonneg (by linarith)]; linarith)
        rw [others_zero_zero, h1, div_one] at g
        rw [abs_of_nonneg (by linarith)] at g hd
        set d := dens b (x - (b 0 - 1))
        have h3 : 4 * b 0 * d ≤ 2 * b 0 - x := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ x - (b 0 - 1))
        have h5 : 0 ≤ (b 0 - 1) * (2 * b 0 - x ^ 2 - x) := mul_nonneg (by linarith) (by nlinarith)
        refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * b 0)
        nlinarith
    linarith
  · have hM2 : dens b 0 ≤ 1 / 2 := by nlinarith
    have hMx : dens b 0 * x ≤ 1 / 2 * x := mul_le_mul_of_nonneg_right hM2 hx
    have hR : RR b x ≤ 1 + x := by
      have g1 := GG_le_one (others b 0) (b 1 + x)
      have g2 := GG_le_one (others b 0) |b 1 - x|
      have g3 := GG_le_one (others b 1) |b 0 - x|
      unfold RR
      split_ifs <;> linarith
    have hj : jj b x ≤ 2 * x := by
      have m1 : max (x - (b 0 - b 1)) 0 ≤ x := max_le (by linarith) hx
      have m2 : max (x - (b 0 + b 1)) 0 ≤ x := max_le (by linarith) hx
      have := mul_le_mul_of_nonneg_left (add_le_add m1 m2) hM0
      linarith [jj_le hb x]
    have h2 : x ≤ x ^ 2 := by nlinarith
    have h3 : x ^ 2 ≤ x ^ 4 := by nlinarith [sq_nonneg x]
    linarith

theorem row_large {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (h1 : b 1 = 1) (ha : 1 < b 0) {x : ℝ}
    (hx : 0 ≤ x) : RR b x + 9 / 10 * jj b x ≤ 1 + 7 / 10 / (b 0 ^ 2 - 1) * x ^ 2 := by
  have hM := dens_zero_mul hb
  have hM0 := dens_nonneg hb 0
  have hR := RR_le hb (by linarith) hx
  have hj := jj_le hb x
  rw [h1] at hR hj
  have ha2 : 0 < b 0 ^ 2 - 1 := by nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = x ^ 2 / (b 0 ^ 2 - 1) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hw1 : w * (b 0 ^ 2 - 1) = x ^ 2 := by rw [hw]; field_simp
  have e1 : max x (b 0 - 1) = b 0 - 1 + max (x - (b 0 - 1)) 0 := by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have e2 : max x (b 0 + 1) = b 0 + 1 + max (x - (b 0 + 1)) 0 := by
    rw [← max_add_add_left]
    congr 1 <;> ring
  rw [e1, e2] at hR
  have p1 : max (x - (b 0 - 1)) 0 ≤ w * (b 0 + 1) / 4 := by
    refine max_le ?_ (by positivity)
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < b 0 - 1)
    nlinarith [sq_nonneg (x - 2 * (b 0 - 1))]
  have p2 : max (x - (b 0 + 1)) 0 ≤ w * (b 0 - 1) / 4 := by
    refine max_le ?_ (div_nonneg (mul_nonneg hw0 (by linarith)) (by norm_num))
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < b 0 + 1)
    nlinarith [sq_nonneg (x - 2 * (b 0 + 1))]
  have p3 := mul_le_mul_of_nonneg_left (add_le_add p1 p2) hM0
  have p4 := mul_le_mul_of_nonneg_right hM hw0
  have e3 : 7 / 10 / (b 0 ^ 2 - 1) * x ^ 2 = 7 / 10 * w := by rw [hw]; ring
  rw [e3]
  nlinarith

end Rows

/-! ### Two simple ranges -/

/-- The main inequality if all magnitudes but two are small. -/
theorem main_small {b : Fin (m + 3) → ℝ} (hb : Generic b) (hanti : Antitone b) (h1 : b 1 = 1)
    (W : WFacts (small b)) (hs : ∑ j, small b j ^ 2 ≤ 1 / 25) :
    Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b := by
  have ha : 1 ≤ b 0 := h1 ▸ hanti (Fin.zero_le _)
  have hS : 0 < ∑ j, small b j ^ 2 := sum_pos (fun j _ => pow_pos (hb.1 _) 2) univ_nonempty
  have hq := qq_ge_first h1 W
  have h := Fc_JJ_le hb hanti (F := fun x => 1 + (2 / 5 * x + (-(9 / 20) * x ^ 2 + 3 * x ^ 4)))
    fun x hx => row_small hb.1 h1 ha hx
  rw [avg_add, Key.avgSign_const, avg_add, avg_add, Key.avgSign_const_mul, Key.avgSign_const_mul,
    Key.avgSign_const_mul] at h
  simp only [sq_abs, Even.pow_abs (show Even 4 by decide)] at h
  rw [mean_sq] at h
  have h4 := mean_pow_four (small b)
  obtain ⟨s, hsd⟩ : ∃ s, s = √(∑ j, small b j ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := hsd ▸ Real.sqrt_pos.2 hS
  have hs2 : s ^ 2 = ∑ j, small b j ^ 2 := hsd ▸ Real.sq_sqrt hS.le
  have h3 := avg_abs_le (small b) hs0 hs2
  rw [← hsd] at hq
  rw [← hs2] at h h4 hs
  have h5 : s ^ 4 ≤ 1 / 25 * s ^ 2 := by nlinarith [sq_nonneg s]
  have h6 : (s ^ 2) ^ 2 = s ^ 4 := by ring
  rw [h6] at h4
  nlinarith [sq_nonneg s]

theorem large_aux {b : Fin (m + 2) → ℝ} (hb : Generic b) (hanti : Antitone b) (h1 : b 1 = 1)
    (ha : 1 < b 0) :
    Fc b + 9 / 10 * JJ b ≤ 1 + 7 / 10 / (b 0 ^ 2 - 1) * ∑ j, small b j ^ 2 := by
  have h := Fc_JJ_le hb hanti (F := fun x => 1 + 7 / 10 / (b 0 ^ 2 - 1) * x ^ 2)
    fun x hx => row_large hb.1 h1 ha hx
  rw [avg_add, Key.avgSign_const, Key.avgSign_const_mul] at h
  simp only [sq_abs] at h
  rwa [mean_sq] at h

/-- The main inequality for `s ≤ 5/2` and `a ≥ 3`. -/
theorem main_large_first {b : Fin (m + 3) → ℝ} (hb : Generic b) (hanti : Antitone b) (h1 : b 1 = 1)
    (W : WFacts (small b)) (hs : √(∑ j, small b j ^ 2) ≤ 5 / 2) (ha : 3 ≤ b 0) :
    Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b := by
  have hS : 0 < ∑ j, small b j ^ 2 := sum_pos (fun j _ => pow_pos (hb.1 _) 2) univ_nonempty
  have h := large_aux hb hanti h1 (by linarith)
  have hs0' := Real.sqrt_pos.2 hS
  have q1 := qq_ge_first h1 W
  have q2 := qq_ge_second hb.1 h1 W hs0'
  obtain ⟨s, hsd⟩ : ∃ s, s = √(∑ j, small b j ^ 2) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = ∑ j, small b j ^ 2 := hsd ▸ Real.sq_sqrt hS.le
  rw [← hsd] at hs hs0' q1 q2
  rw [← hs2] at h
  have h2 : 7 / 10 / (b 0 ^ 2 - 1) ≤ 7 / 80 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
  refine h.trans (add_le_add le_rfl (h3.trans ?_))
  rcases le_total s 1 with h4 | h4
  · have h5 : s ^ 2 ≤ s := by nlinarith
    have h6 : s ^ 4 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
    linarith
  · have h5 : s * (1 - 0.7693 / s) = s - 0.7693 := by field_simp
    have h6 := mul_le_mul_of_nonneg_left q2 hs0'.le
    rw [h5] at h6
    refine le_of_mul_le_mul_left ?_ hs0'
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hs))
      (by linarith : 0 ≤ s + 7 / 2)]

/-- The main inequality for `s ≥ 2` and `a ≥ 5/4 * s`. -/
theorem main_large_second {b : Fin (m + 3) → ℝ} (hb : Generic b) (hanti : Antitone b) (h1 : b 1 = 1)
    (W : WFacts (small b)) (hs : 2 ≤ √(∑ j, small b j ^ 2))
    (ha : 5 / 4 * √(∑ j, small b j ^ 2) ≤ b 0) :
    Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b := by
  have hS : 0 < ∑ j, small b j ^ 2 := sum_pos (fun j _ => pow_pos (hb.1 _) 2) univ_nonempty
  have h := large_aux hb hanti h1 (by linarith)
  have q2 := qq_ge_second hb.1 h1 W (by linarith)
  obtain ⟨s, hsd⟩ : ∃ s, s = √(∑ j, small b j ^ 2) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = ∑ j, small b j ^ 2 := hsd ▸ Real.sq_sqrt hS.le
  rw [← hsd] at hs ha q2
  rw [← hs2] at h
  have h2 : 0.7693 / s ≤ 0.7693 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have h3 : 21 / 16 * s ^ 2 ≤ b 0 ^ 2 - 1 := by nlinarith
  have h4 : 7 / 10 / (b 0 ^ 2 - 1) * s ^ 2 ≤ 8 / 15 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
    linarith
  norm_num at h2 q2
  linarith

/-- With `s = √(∑ small b j ^ 2)` only two ranges remain: `1/5 ≤ s ≤ 9/4`, `1 ≤ a ≤ 3`, and
`s ≥ 9/4`, `1 ≤ a ≤ 5/4 * s`. -/
theorem main_of_ranges {b : Fin (m + 3) → ℝ} (hb : Generic b) (hanti : Antitone b) (h1 : b 1 = 1)
    (W : WFacts (small b))
    (H1 : 1 / 5 ≤ √(∑ j, small b j ^ 2) → √(∑ j, small b j ^ 2) ≤ 9 / 4 → 1 ≤ b 0 → b 0 ≤ 3 →
      Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b)
    (H2 : 9 / 4 ≤ √(∑ j, small b j ^ 2) → 1 ≤ b 0 → b 0 ≤ 5 / 4 * √(∑ j, small b j ^ 2) →
      Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b) :
    Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b := by
  have ha : 1 ≤ b 0 := h1 ▸ hanti (Fin.zero_le _)
  rcases le_total (√(∑ j, small b j ^ 2)) (1 / 5) with h | h
  · refine main_small hb hanti h1 W ?_
    have h2 := (Real.sqrt_le_left (by norm_num)).1 h
    norm_num at h2 ⊢
    exact h2
  rcases le_total (√(∑ j, small b j ^ 2)) (9 / 4) with h2 | h2
  · rcases le_total (b 0) 3 with h3 | h3
    · exact H1 h h2 ha h3
    · exact main_large_first hb hanti h1 W (by linarith) h3
  · rcases le_total (b 0) (5 / 4 * √(∑ j, small b j ^ 2)) with h3 | h3
    · exact H2 h2 ha h3
    · exact main_large_second hb hanti h1 W (by linarith) h3

end Shepp
