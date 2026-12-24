import Shepp.Exponents.Normal

/-!
# Exact formulas for `GG` and `dens`, and their normal versions

`hh c t = E (|Z| - t)⁺` for `Z = ∑ c j * u j`. Conditioning on all but one coordinate gives `GG`, and
conditioning on all but two gives `dens`, in terms of `hh` of the remaining magnitudes. The formulas
hold for every symmetric law, so we prove them for a symmetric random variable `X` (`Exact.Sym`) and
use them for `Z` and for a normal variable.
-/

open MeasureTheory Finset

namespace Shepp

variable {m N : ℕ}

/-- `E (|Z| - t)⁺`. -/
noncomputable def hh (c : Fin N → ℝ) (t : ℝ) : ℝ := ∫ u, max (|lin c u| - t) 0 ∂cube N

/-- `E (|G| - y)⁺`, `G` normal with variance `1 / 3`. -/
noncomputable def etaN (y : ℝ) : ℝ := ∫ z, max (|z| - y) 0 * gauss z

/-- `E (s * |G| - t)⁺`. -/
noncomputable def hN (s t : ℝ) : ℝ := s * etaN (t / s)

/-- `P (0 < G < y)`. -/
noncomputable def Φ0 (y : ℝ) : ℝ := ∫ z in (0 : ℝ)..y, gauss z

namespace Exact

open Shepp.Normal (continuous_gauss)

/-! ### Trapezoids -/

theorem max_pair (w z : ℝ) :
    max (w - z) 0 + max (w + z) 0 = 2 * max w 0 + max (|z| - |w|) 0 := by
  rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases w with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rw [h, h'] <;> simp only [max_def] <;> split_ifs <;> linarith

/-- The trapezoid with corners `±p`, `±q`. -/
noncomputable def tz (p q y : ℝ) : ℝ := max (y + p) 0 - max (y + q) 0 - max (y - q) 0 + max (y - p) 0

theorem tz_half {p : ℝ} (hp : 0 ≤ p) (y : ℝ) :
    max (y + p) 0 + max (y - p) 0 = y + |y| + max (p - |y|) 0 := by
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp only [max_def] <;> split_ifs <;> linarith

theorem tz_eq {p : ℝ} (hp : 0 ≤ p) (q y : ℝ) : tz p q y = max (p - |y|) 0 - max (|q| - |y|) 0 := by
  have h1 := tz_half hp y
  have h2 := tz_half (abs_nonneg q) y
  have h3 : max (y + |q|) 0 + max (y - |q|) 0 = max (y + q) 0 + max (y - q) 0 := by
    rcases abs_choice q with h | h <;> rw [h]
    rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  unfold tz
  linarith

theorem tz_neg {p : ℝ} (hp : 0 ≤ p) (q y : ℝ) : tz p q (-y) = tz p q y := by
  rw [tz_eq hp, tz_eq hp, abs_neg]

theorem tz_nonneg {p q : ℝ} (h : |q| ≤ p) (y : ℝ) : 0 ≤ tz p q y := by
  rw [tz_eq ((abs_nonneg q).trans h), sub_nonneg]
  exact max_le_max (by linarith) le_rfl

theorem tz_le {p : ℝ} (hp : 0 ≤ p) (q y : ℝ) : tz p q y ≤ p := by
  rw [tz_eq hp]
  have h1 : max (p - |y|) 0 ≤ p := max_le (by linarith [abs_nonneg y]) hp
  linarith [le_max_right (|q| - |y|) 0]

theorem continuous_tz (p q : ℝ) : Continuous (tz p q) := by
  unfold tz
  fun_prop

theorem tent {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x : ℝ => max (p - |x|) 0) ∧ ∫ x : ℝ, max (p - |x|) 0 = p ^ 2 := by
  constructor
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro (isCompact_Icc (a := -p) (b := p)) fun x hx => ?_)
    refine max_eq_right (sub_nonpos.2 (le_of_lt ?_))
    by_contra h
    exact hx (abs_le.1 (not_lt.1 h))
  · rw [integral_comp_abs (f := fun x => max (p - x) 0)]
    have h1 : ∫ x in Set.Ioi (0 : ℝ), max (p - x) 0 = ∫ x in Set.Ioc (0 : ℝ) p, max (p - x) 0 := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun x hx => hx.1) fun x hx => ?_)
      refine max_eq_right (sub_nonpos.2 (le_of_lt ?_))
      by_contra h
      exact hx.2 ⟨hx.1, not_lt.1 h⟩
    have h2 : ∫ x in Set.Ioc (0 : ℝ) p, max (p - x) 0 = ∫ x in Set.Ioc (0 : ℝ) p, (p - x) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx => max_eq_left (sub_nonneg.2 hx.2)
    rw [h1, h2, ← intervalIntegral.integral_of_le hp, intervalIntegral.integral_sub
      (by simp) (by simp), intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring

theorem tz_total {p : ℝ} (hp : 0 ≤ p) (q w : ℝ) :
    Integrable (fun x : ℝ => tz p q (w - x)) ∧ ∫ x : ℝ, tz p q (w - x) = p ^ 2 - q ^ 2 := by
  obtain ⟨i1, e1⟩ := tent hp
  obtain ⟨i2, e2⟩ := tent (abs_nonneg q)
  have h : (fun x : ℝ => tz p q x) = fun x => max (p - |x|) 0 - max (|q| - |x|) 0 :=
    funext fun x => tz_eq hp q x
  have i : Integrable (fun x : ℝ => tz p q x) := by
    rw [h]
    exact i1.sub i2
  refine ⟨i.comp_sub_left w, ?_⟩
  rw [integral_sub_left_eq_self (fun x : ℝ => tz p q x) volume w, h, integral_sub i1 i2, e1, e2, sq_abs]

/-! ### Symmetric random variables -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- `X` is a symmetric random variable with a mean. -/
structure Sym (μ : Measure Ω) (X : Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  meas : Measurable X
  int : Integrable X μ
  sym : ∀ F : ℝ → ℝ, ∫ ω, F (-X ω) ∂μ = ∫ ω, F (X ω) ∂μ

/-- `E (|X| - t)⁺`. -/
noncomputable def H (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℝ := ∫ ω, max (|X ω| - t) 0 ∂μ

theorem Sym.int_H (h : Sym μ X) (t : ℝ) : Integrable (fun ω => max (|X ω| - t) 0) μ := by
  have := h.prob
  exact (h.int.abs.sub (integrable_const t)).pos_part

theorem Sym.int_tri (h : Sym μ X) (w : ℝ) : Integrable (fun ω => max (w - X ω) 0) μ := by
  have := h.prob
  exact ((integrable_const w).sub h.int).pos_part

theorem Sym.antitone (h : Sym μ X) : Antitone (H μ X) := fun s t hst =>
  integral_mono (h.int_H t) (h.int_H s) fun _ => max_le_max (by linarith) le_rfl

theorem Sym.tri (h : Sym μ X) (w : ℝ) :
    ∫ ω, max (w - X ω) 0 ∂μ = max w 0 + H μ X |w| / 2 := by
  have := h.prob
  have i2 : Integrable (fun ω => max (w + X ω) 0) μ := ((integrable_const w).add h.int).pos_part
  have e : ∫ ω, max (w + X ω) 0 ∂μ = ∫ ω, max (w - X ω) 0 ∂μ := by
    have := h.sym (fun x => max (w - x) 0)
    simpa only [sub_neg_eq_add] using this
  have s := integral_add (h.int_tri w) i2
  simp only [max_pair] at s
  rw [integral_add (integrable_const _) (h.int_H _), integral_const, e, probReal_univ, one_smul] at s
  unfold H
  linarith

theorem Sym.tz (h : Sym μ X) (p q w : ℝ) : ∫ ω, tz p q (w - X ω) ∂μ
    = tz p q w + (H μ X |w + p| - H μ X |w + q| - H μ X |w - q| + H μ X |w - p|) / 2 := by
  have e : ∀ ω, Exact.tz p q (w - X ω) = max (w + p - X ω) 0 - max (w + q - X ω) 0
      - max (w - q - X ω) 0 + max (w - p - X ω) 0 := by
    intro ω
    unfold Exact.tz
    rw [show w - X ω + p = w + p - X ω by ring, show w - X ω + q = w + q - X ω by ring,
      show w - X ω - q = w - q - X ω by ring, show w - X ω - p = w - p - X ω by ring]
  simp only [e]
  have s1 := integral_add (((h.int_tri (w + p)).sub (h.int_tri (w + q))).sub (h.int_tri (w - q)))
    (h.int_tri (w - p))
  have s2 := integral_sub ((h.int_tri (w + p)).sub (h.int_tri (w + q))) (h.int_tri (w - q))
  have s3 := integral_sub (h.int_tri (w + p)) (h.int_tri (w + q))
  simp only [Pi.sub_apply] at s1 s2 s3
  rw [s1, s2, s3, h.tri, h.tri, h.tri, h.tri]
  unfold Exact.tz
  ring

theorem Sym.tz_zero (h : Sym μ X) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (∫ ω, Exact.tz (c + t) (c - t) (0 - X ω) ∂μ) / (2 * c)
      = min 1 (t / c) - (H μ X |c - t| - H μ X (c + t)) / (2 * c) := by
  have e : Exact.tz (c + t) (c - t) 0 = 2 * c * min 1 (t / c) := by
    rw [tz_eq (by linarith), abs_zero, sub_zero, sub_zero, max_eq_left (by linarith),
      max_eq_left (abs_nonneg _)]
    rcases le_total t c with h1 | h1
    · rw [min_eq_right ((div_le_one hc).2 h1), abs_of_nonneg (by linarith)]
      field_simp
      ring
    · rw [min_eq_left ((one_le_div hc).2 h1), abs_of_nonpos (by linarith)]
      ring
  rw [h.tz, e, zero_add, zero_add, zero_sub, zero_sub, abs_neg, abs_neg,
    abs_of_nonneg (show 0 ≤ c + t by linarith)]
  field_simp
  ring

theorem Sym.tz_dens (h : Sym μ X) {a b t : ℝ} (hb : 0 < b) (hab : b ≤ a) (ht : 0 ≤ t) :
    ∫ ω, Exact.tz (b + a) (b - a) (t - X ω) ∂μ
      = (2 * min (2 * b) (max (a + b - t) 0) + H μ X |a + b - t| + H μ X (a + b + t)
        - H μ X |a - b - t| - H μ X (a - b + t)) / 2 := by
  have e : Exact.tz (b + a) (b - a) t = min (2 * b) (max (a + b - t) 0) := by
    rw [tz_eq (by linarith), abs_of_nonneg ht, abs_of_nonpos (by linarith : b - a ≤ 0)]
    rcases le_total t (a - b) with h1 | h1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
        min_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith : -(b - a) - t ≤ 0), min_eq_right (max_le (by linarith) (by linarith)),
        sub_zero, add_comm b a]
  rw [h.tz, e, show t + (b + a) = a + b + t by ring, show t + (b - a) = -(a - b - t) by ring,
    show t - (b - a) = a - b + t by ring, show t - (b + a) = -(a + b - t) by ring, abs_neg, abs_neg,
    abs_of_nonneg (show 0 ≤ a + b + t by linarith), abs_of_nonneg (show 0 ≤ a - b + t by linarith)]
  ring

/-- `E (B - |X|)⁺ - E (A - |X|)⁺` as an integral of probabilities. -/
theorem layer [IsProbabilityMeasure μ] (hX : Measurable X) {A B : ℝ} (hAB : A ≤ B) :
    ∫ ω, (max (B - |X ω|) 0 - max (A - |X ω|) 0) ∂μ = ∫ y in A..B, μ.real {ω | |X ω| < y} := by
  have pt : ∀ r : ℝ, max (B - r) 0 - max (A - r) 0 = ∫ y in A..B, if r < y then (1 : ℝ) else 0 := by
    intro r
    have e : (fun y : ℝ => if r < y then (1 : ℝ) else 0) = (Set.Ioi r).indicator fun _ => 1 := by
      ext y
      simp [Set.indicator]
    rw [intervalIntegral.integral_of_le hAB, e, setIntegral_indicator measurableSet_Ioi,
      Set.Ioc_inter_Ioi, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_one]
    rcases le_total A r with h | h
    · rw [max_eq_right (sub_nonpos.2 h), sup_eq_right.2 h, sub_zero]
    · rw [max_eq_left (sub_nonneg.2 h), sup_eq_left.2 h, max_eq_left (by linarith),
        max_eq_left (by linarith)]
      ring
  simp only [pt]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc A B)) :=
    ⟨by rw [Measure.restrict_apply_univ, Set.uIoc]; exact measure_Ioc_lt_top⟩
  rw [← intervalIntegral_integral_swap (f := fun y ω => if |X ω| < y then (1 : ℝ) else 0)]
  · refine intervalIntegral.integral_congr fun y _ => ?_
    have hm : MeasurableSet {ω | |X ω| < y} := measurableSet_lt hX.abs measurable_const
    have e : (fun ω => if |X ω| < y then (1 : ℝ) else 0) = {ω | |X ω| < y}.indicator fun _ => 1 := by
      ext ω
      simp [Set.indicator]
    simp only [e]
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  · refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun p => ?_)
    · exact Measurable.ite (measurableSet_lt (hX.comp measurable_snd).abs measurable_fst)
        measurable_const measurable_const
    · show ‖if |X p.2| < p.1 then (1 : ℝ) else 0‖ ≤ 1
      split_ifs <;> simp

theorem intervalIntegrable_prob [IsProbabilityMeasure μ] (A B : ℝ) :
    IntervalIntegrable (fun y => μ.real {ω | |X ω| < y}) volume A B :=
  Monotone.intervalIntegrable fun _ _ h => measureReal_mono fun _ hω => lt_of_lt_of_le hω h

theorem layer_compare {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} {X' : Ω' → ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (hX : Measurable X) (hX' : Measurable X')
    {A B ε : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hε : ∀ y, 0 ≤ y → μ.real {ω | |X ω| < y} ≤ μ'.real {ω | |X' ω| < y} + ε) :
    ∫ ω, (max (B - |X ω|) 0 - max (A - |X ω|) 0) ∂μ
      ≤ ∫ ω, (max (B - |X' ω|) 0 - max (A - |X' ω|) 0) ∂μ' + ε * (B - A) := by
  rw [layer hX hAB, layer hX' hAB]
  have h := intervalIntegral.integral_mono_on hAB (intervalIntegrable_prob (μ := μ) (X := X) A B)
    ((intervalIntegrable_prob (μ := μ') (X := X') A B).add intervalIntegrable_const)
    fun y hy => hε y (hA.trans hy.1)
  rw [intervalIntegral.integral_add (intervalIntegrable_prob A B) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-! ### Conditioning on all but one coordinate -/

theorem sym_lin (c : Fin N → ℝ) : Sym (cube N) (lin c) where
  prob := inferInstance
  meas := Key.measurable_lin c
  int := Analytic.integrable_comp_lin c (F := fun x => x) continuous_id
  sym F := by
    have h := integral_neg_eq_self (fun u => F (lin c u)) (cube N)
    simpa only [Key.lin_neg] using h

theorem unif_window {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (r : ℝ) :
    unif.real {x | |c * x + r| ≤ t} = tz (c + t) (c - t) r / (2 * c) := by
  have h := Density.unif_affine hc r (A := Set.Icc (-t) t) measurableSet_Icc
  have e1 : {x | |c * x + r| ≤ t} = {x | c * x + r ∈ Set.Icc (-t) t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  have e2 : Set.Icc (-t) t ∩ {x | |x - r| ≤ c} = Set.Icc (max (-t) (r - c)) (min t (r + c)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, abs_le, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, by linarith, by linarith⟩
  have e3 : max (min t (r + c) - max (-t) (r - c)) 0 = tz (c + t) (c - t) r := by
    unfold tz
    rcases le_total t (r + c) with h1 | h1 <;> rcases le_total (-t) (r - c) with h2 | h2 <;>
      simp only [h1, h2, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
      simp only [max_def] <;> split_ifs <;> linarith
  rw [measureReal_def, e1, h, e2, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal', e3]
  ring

theorem prob_window {c : Fin (N + 1) → ℝ} (hc : 0 < c 0) {t : ℝ} (ht : 0 ≤ t) (w : ℝ) :
    (cube (N + 1)).real {u | |w - lin c u| ≤ t}
      = (∫ z, tz (c 0 + t) (c 0 - t) (w - lin (others c 0) z) ∂cube N) / (2 * c 0) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => unif) 0
  set S : Set (ℝ × (Fin N → ℝ)) := {p | |w - (c 0 * p.1 + lin (others c 0) p.2)| ≤ t} with hSdef
  have hS : MeasurableSet S := by
    have : Measurable fun p : ℝ × (Fin N → ℝ) => |w - (c 0 * p.1 + lin (others c 0) p.2)| :=
      (measurable_const.sub ((measurable_fst.const_mul _).add
        ((Key.measurable_lin _).comp measurable_snd))).abs
    exact measurableSet_le this measurable_const
  have h1 := hmp.measureReal_preimage hS.nullMeasurableSet
  have h2 : {u : Fin (N + 1) → ℝ | |w - lin c u| ≤ t}
      = (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) ⁻¹' S := by
    ext u
    have : lin c u = c 0 * u 0 + lin (others c 0) fun j => u ((0 : Fin (N + 1)).succAbove j) := by
      simp [lin, others, Fin.sum_univ_succAbove _ 0]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hSdef, this]
    rfl
  have h3 : (unif.prod (cube N)).real S = ∫ z, unif.real ((fun x => (x, z)) ⁻¹' S) ∂cube N := by
    rw [measureReal_def, Measure.prod_apply_symm hS]
    simp only [measureReal_def]
    exact (integral_toReal (measurable_measure_prodMk_right hS).aemeasurable
      (ae_of_all _ fun z => measure_lt_top _ _)).symm
  rw [h2]
  refine (h1.trans h3).trans ?_
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h4 : (fun x : ℝ => (x, z)) ⁻¹' S = {x | |c 0 * x + (lin (others c 0) z - w)| ≤ t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hSdef]
    rw [abs_sub_comm, add_sub_assoc]
  show unif.real ((fun x : ℝ => (x, z)) ⁻¹' S) = _
  rw [h4, unif_window hc ht, ← neg_sub w, tz_neg (by linarith)]

theorem GG_window {c : Fin (N + 1) → ℝ} (hc : ∀ j, 0 < c j) {t : ℝ} (ht : 0 ≤ t) :
    GG c t = (∫ z, tz (c 0 + t) (c 0 - t) (0 - lin (others c 0) z) ∂cube N) / (2 * c 0) := by
  rw [← prob_window (hc 0) ht]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [Key.null_lin_eq hc t, Key.null_lin_eq hc (-t)] with u h1 h2
  simp only [zero_sub, abs_neg]
  refine ⟨le_of_lt, fun h => lt_of_le_of_ne h fun h3 => ?_⟩
  rcases (abs_eq ht).1 h3 with h4 | h4
  · exact h1 h4
  · exact h2 h4

theorem dens_window {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (t : ℝ) :
    dens b t = (∫ z, tz (b 1 + b 0) (b 1 - b 0) (t - lin (small b) z) ∂cube m) / (4 * b 0 * b 1) := by
  have h1 : others b 0 0 = b 1 := by simp [others]
  have h := prob_window (c := others b 0) (hb _) (hb 0).le t
  rw [h1] at h
  have h0 := hb 0
  have h1' := hb 1
  unfold dens
  rw [h, div_div]
  unfold small
  congr 1
  ring

/-! ### The normal law -/

theorem gauss_nonneg (x : ℝ) : 0 ≤ gauss x := by
  unfold gauss
  positivity

theorem gauss_neg (x : ℝ) : gauss (-x) = gauss x := by
  unfold gauss
  rw [neg_sq]

theorem gauss_eq (x : ℝ) : gauss x = √(3 / (2 * Real.pi)) * Real.exp (-(3 / 2) * x ^ 2) := by
  unfold gauss
  ring_nf

theorem integrable_gauss : Integrable gauss := by
  rw [funext gauss_eq]
  exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _

theorem integral_gauss : ∫ x, gauss x = 1 := by
  have hπ := Real.pi_pos
  simp only [gauss_eq]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity), Real.sqrt_eq_one]
  field_simp

/-- The normal law with variance `1 / 3`. -/
noncomputable def nu : Measure ℝ := volume.withDensity fun z => ENNReal.ofReal (gauss z)

theorem integral_nu (F : ℝ → ℝ) : ∫ z, F z ∂nu = ∫ z, F z * gauss z := by
  unfold nu
  rw [integral_withDensity_eq_integral_toReal_smul
    continuous_gauss.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (ENNReal.ofReal (gauss x)).toReal • F x = F x * gauss x
  rw [ENNReal.toReal_ofReal (gauss_nonneg x), smul_eq_mul, mul_comm]

theorem nu_real {A : Set ℝ} (hA : MeasurableSet A) : nu.real A = ∫ z in A, gauss z := by
  rw [measureReal_def, nu, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal
    integrable_gauss.integrableOn (ae_of_all _ gauss_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg gauss_nonneg)]

instance : IsProbabilityMeasure nu := by
  constructor
  rw [nu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_gauss (ae_of_all _ gauss_nonneg), integral_gauss,
    ENNReal.ofReal_one]

theorem nu_abs {r : ℝ} (hr : 0 ≤ r) : nu.real {z | |z| < r} = ∫ z in (-r)..r, gauss z := by
  have h : {z : ℝ | |z| < r} = Set.Ioo (-r) r := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt]
  rw [h, nu_real measurableSet_Ioo, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]

theorem sym_nu (s : ℝ) : Sym nu fun z => s * z where
  prob := inferInstance
  meas := measurable_id.const_mul s
  int := by
    refine Integrable.const_mul ?_ s
    unfold nu
    rw [integrable_withDensity_iff continuous_gauss.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have h := (integrable_mul_exp_neg_mul_sq (b := 3 / 2) (by norm_num)).const_mul
      √(3 / (2 * Real.pi))
    refine h.congr (ae_of_all _ fun x => ?_)
    show _ = x * (ENNReal.ofReal (gauss x)).toReal
    rw [ENNReal.toReal_ofReal (gauss_nonneg x), gauss_eq]
    ring
  sym F := by
    rw [integral_nu fun z => F (-(s * z)), integral_nu fun z => F (s * z),
      ← integral_neg_eq_self (fun z => F (s * z) * gauss z) volume]
    simp only [mul_neg, gauss_neg]

theorem hN_eq {s : ℝ} (hs : 0 < s) (t : ℝ) : hN s t = H nu (fun z => s * z) t := by
  unfold hN etaN H
  rw [integral_nu fun z => max (|s * z| - t) 0, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show s * (max (|z| - t / s) 0 * gauss z) = max (|s * z| - t) 0 * gauss z
  rw [← mul_assoc, mul_max_of_nonneg _ _ hs.le, mul_zero, abs_mul, abs_of_pos hs, mul_sub,
    mul_div_cancel₀ _ hs.ne']

/-! ### Comparison after scaling -/

theorem norm_pos {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) : 0 < √(∑ j, c j ^ 2) :=
  Real.sqrt_pos.2 (sum_pos (fun j _ => pow_pos (hc j) 2) univ_nonempty)

theorem prob_le_scaled {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) {β : ℝ}
    (hβ : ∀ j, c j ≤ β * √(∑ j, c j ^ 2)) (hβ' : β ≤ 0.45) {y : ℝ} (hy : 0 ≤ y) :
    (cube (m + 1)).real {u | |lin c u| < y}
      ≤ nu.real {z | |√(∑ j, c j ^ 2) * z| < y} + 0.09 * β ^ 2 := by
  have hs := norm_pos hc
  have h := prob_sub_normal (fun j => div_pos (hc j) hs) (Analytic.sum_scale hc)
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
    (hβ : ∀ j, c j ≤ β * √(∑ j, c j ^ 2)) (hβ' : β ≤ 0.45) (x : ℝ) :
    dens c x ≤ gauss (x / √(∑ j, c j ^ 2)) / √(∑ j, c j ^ 2) + 0.14 * β ^ 2 / √(∑ j, c j ^ 2) := by
  have hs := norm_pos hc
  have h := dens_sub_normal (fun j => div_pos (hc j) hs) (Analytic.sum_scale hc)
    (fun j => (div_le_iff₀ hs).2 (hβ j)) hβ' (x / √(∑ j, c j ^ 2))
  rw [Analytic.dens_scale c hs] at h
  rw [← add_div, le_div_iff₀ hs]
  linarith [(abs_le.1 h).2]

end Exact

open Exact
open Shepp.Normal (continuous_gauss)

/-! ### Exact formulas -/

/-- `GG` in terms of the other magnitudes. -/
theorem GG_eq {c : Fin (N + 1) → ℝ} (hc : ∀ j, 0 < c j) {t : ℝ} (ht : 0 ≤ t) :
    GG c t = min 1 (t / c 0)
      - (hh (others c 0) |c 0 - t| - hh (others c 0) (c 0 + t)) / (2 * c 0) := by
  rw [GG_window hc ht]
  exact (sym_lin (others c 0)).tz_zero (hc 0) ht

/-- The density in terms of all magnitudes but the first two. -/
theorem dens_eq_hh {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (h : b 1 ≤ b 0) {t : ℝ} (ht : 0 ≤ t) :
    dens b t = (2 * min (2 * b 1) (max (b 0 + b 1 - t) 0)
      + hh (small b) |b 0 + b 1 - t| + hh (small b) (b 0 + b 1 + t)
      - hh (small b) |b 0 - b 1 - t| - hh (small b) (b 0 - b 1 + t)) / (8 * b 0 * b 1) := by
  rw [dens_window hb, (sym_lin (small b)).tz_dens (hb 1) h ht, div_div]
  unfold hh H
  congr 1
  ring

/-! ### Bounds for `hh` -/

theorem hh_nonneg (c : Fin N → ℝ) (t : ℝ) : 0 ≤ hh c t := integral_nonneg fun _ => le_max_right _ _

theorem hh_antitone (c : Fin N → ℝ) : Antitone (hh c) := (sym_lin c).antitone

theorem hh_ge {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) (t : ℝ) :
    0.45 * √(∑ j, c j ^ 2) - t ≤ hh c t := by
  have h1 := le_integral_abs hc
  have i := (sym_lin c).int.abs
  have h2 : ∫ u, (|lin c u| - t) ∂cube (m + 1) ≤ hh c t :=
    integral_mono (i.sub (integrable_const t)) ((sym_lin c).int_H t) fun _ => le_max_left _ _
  rw [integral_sub i (integrable_const t), integral_const, probReal_univ, one_smul] at h2
  linarith

theorem hh_le_const {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) {t : ℝ} (ht : 0 ≤ t) :
    hh c t ≤ 0.578 * √(∑ j, c j ^ 2) :=
  (integral_mono ((sym_lin c).int_H t) (sym_lin c).int.abs fun _ =>
    max_le (by linarith) (abs_nonneg _)).trans (integral_abs_le hc)

theorem hh_le_quad {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) {K : ℝ}
    (hK : ∀ x, dens c x * √(∑ j, c j ^ 2) ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    hh c t ≤ 0.578 * √(∑ j, c j ^ 2) - t + K * t ^ 2 / √(∑ j, c j ^ 2) := by
  have hs := norm_pos hc
  obtain ⟨i0, e0⟩ := tent ht
  have hF : Continuous fun x : ℝ => max (t - |x|) 0 := by fun_prop
  have i := (sym_lin c).int.abs
  have i1 : Integrable (fun u => |lin c u| - t) (cube (m + 1)) := i.sub (integrable_const t)
  have i2 : Integrable (fun u => max (t - |lin c u|) 0) (cube (m + 1)) :=
    Analytic.integrable_comp_lin c (F := fun x => max (t - |x|) 0) hF
  have h1 : hh c t = ∫ u, (|lin c u| - t + max (t - |lin c u|) 0) ∂cube (m + 1) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show max (|lin c u| - t) 0 = |lin c u| - t + max (t - |lin c u|) 0
    simp only [max_def]
    split_ifs <;> linarith
  rw [h1, integral_add i1 i2, integral_sub i (integrable_const t), integral_const, probReal_univ,
    one_smul, Key.integral_lin hc hF.measurable]
  have h2 : ∫ x, dens c x * max (t - |x|) 0 ≤ ∫ x : ℝ, K / √(∑ j, c j ^ 2) * max (t - |x|) 0 := by
    refine integral_mono ((integrable_dens hc).mul_bdd (c := t) hF.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)) (i0.const_mul _) fun x => ?_
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [abs_nonneg x]) ht
    · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hs).2 (hK x)) (le_max_right _ _)
  rw [integral_const_mul, e0, div_mul_eq_mul_div] at h2
  linarith [integral_abs_le hc]

theorem hh_le_two (c : Fin N → ℝ) {t : ℝ} (ht : 0 < t) :
    hh c t ≤ √(∑ j, c j ^ 2) ^ 2 / (12 * t) := by
  have h : hh c t ≤ ∫ u, lin c u ^ 2 / (4 * t) ∂cube N := by
    refine integral_mono ((sym_lin c).int_H t)
      ((Analytic.integrable_comp_lin c (F := fun x => x ^ 2) (by fun_prop)).div_const _) fun u => ?_
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀ (by positivity), ← sq_abs]
    nlinarith [sq_nonneg (|lin c u| - 2 * t)]
  rw [integral_div, integral_lin_sq] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

theorem hh_le_four (c : Fin N → ℝ) {t : ℝ} (ht : 0 < t) :
    hh c t ≤ 9 * √(∑ j, c j ^ 2) ^ 4 / (256 * t ^ 3) := by
  have h : hh c t ≤ ∫ u, lin c u ^ 4 * (27 / (256 * t ^ 3)) ∂cube N := by
    refine integral_mono ((sym_lin c).int_H t)
      ((Analytic.integrable_comp_lin c (F := fun x => x ^ 4) (by fun_prop)).mul_const _) fun u => ?_
    refine max_le ?_ (by positivity)
    have e : lin c u ^ 4 = |lin c u| ^ 4 := (Even.pow_abs (by decide) _).symm
    rw [e, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h0 := abs_nonneg (lin c u)
    have : 0 ≤ (3 * |lin c u| - 4 * t) ^ 2 * (3 * |lin c u| ^ 2 + 8 * t * |lin c u| + 16 * t ^ 2) := by
      positivity
    linarith
  rw [integral_mul_const] at h
  refine (h.trans (mul_le_mul_of_nonneg_right (integral_lin_four_le c) (by positivity))).trans
    (le_of_eq ?_)
  ring

/-- `E min (|Z|, 1) = E |Z| - E (|Z| - 1)⁺`. -/
theorem qq_ge {b : Fin (m + 3) → ℝ} (hb : ∀ j, 0 < b j) (h1 : b 1 = 1) :
    0.45 * √(∑ j, small b j ^ 2) - hh (small b) 1 ≤ qq b := by
  have h := le_integral_abs (c := small b) fun j => hb _
  have e : qq b = ∫ u, (|lin (small b) u| - max (|lin (small b) u| - 1) 0) ∂cube (m + 1) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show min (|lin (small b) u| / b 1) 1 = |lin (small b) u| - max (|lin (small b) u| - 1) 0
    rw [h1, div_one]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  rw [e, integral_sub (sym_lin (small b)).int.abs ((sym_lin (small b)).int_H 1)]
  unfold hh
  linarith

/-! ### `etaN`, `hN` and `Φ0` -/

theorem etaN_nonneg (y : ℝ) : 0 ≤ etaN y :=
  integral_nonneg fun z => mul_nonneg (le_max_right _ _) (gauss_nonneg z)

theorem hN_nonneg {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : 0 ≤ hN s t := mul_nonneg hs (etaN_nonneg _)

theorem hN_antitone {s : ℝ} (hs : 0 < s) : Antitone (hN s) := by
  rw [funext (hN_eq hs)]
  exact (sym_nu s).antitone

theorem hN_mono {s s' : ℝ} (hs : 0 < s) (h : s ≤ s') (t : ℝ) : hN s t ≤ hN s' t := by
  rw [hN_eq hs, hN_eq (hs.trans_le h)]
  refine integral_mono ((sym_nu s).int_H t) ((sym_nu s').int_H t) fun z => max_le_max ?_ le_rfl
  have := mul_le_mul_of_nonneg_right h (abs_nonneg z)
  rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (hs.trans_le h)]
  linarith

theorem etaN_zero : etaN 0 = 2 / 3 * √(3 / (2 * Real.pi)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 3 / 2) two_pos
    (by norm_num) (by norm_num)
  simp only [Real.rpow_one, Real.rpow_two] at h
  norm_num [Real.rpow_neg_one] at h
  have e : ∀ z : ℝ, max (|z| - 0) 0 * gauss z
      = (fun x => √(3 / (2 * Real.pi)) * (x * Real.exp (-(3 / 2 * x ^ 2)))) |z| := by
    intro z
    simp only [sub_zero, max_eq_left (abs_nonneg z), gauss_eq, sq_abs, neg_mul]
    ring
  unfold etaN
  simp only [e]
  rw [integral_comp_abs (f := fun x => √(3 / (2 * Real.pi)) * (x * Real.exp (-(3 / 2 * x ^ 2)))),
    integral_const_mul, h]
  ring

theorem Φ0_sub (x y : ℝ) : Φ0 y - Φ0 x = ∫ z in x..y, gauss z :=
  intervalIntegral.integral_interval_sub_left (continuous_gauss.intervalIntegrable _ _)
    (continuous_gauss.intervalIntegrable _ _)

theorem continuous_Φ0 : Continuous Φ0 :=
  intervalIntegral.continuous_primitive (fun _ _ => continuous_gauss.intervalIntegrable _ _) 0

theorem Φ0_neg (y : ℝ) : Φ0 (-y) = -Φ0 y := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := y) gauss
  simp only [gauss_neg, neg_zero] at h
  unfold Φ0
  rw [h, intervalIntegral.integral_symm]

theorem etaN_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    etaN x - etaN y = ∫ z in x..y, (1 - 2 * Φ0 z) := by
  have h1 : ∀ t, etaN t = ∫ z, max (|z| - t) 0 ∂nu := fun t =>
    (integral_nu fun z => max (|z| - t) 0).symm
  have hi : Integrable (fun z : ℝ => |z|) nu := by
    have := (sym_nu 1).int.abs
    simpa only [one_mul] using this
  have i : ∀ t : ℝ, Integrable (fun z : ℝ => max (|z| - t) 0) nu := fun t =>
    (hi.sub (integrable_const t)).pos_part
  have j : ∀ t : ℝ, Integrable (fun z : ℝ => max (t - |z|) 0) nu := fun t =>
    ((integrable_const t).sub hi).pos_part
  have e : ∀ z : ℝ, max (|z| - x) 0 - max (|z| - y) 0
      = y - x - (max (y - |z|) 0 - max (x - |z|) 0) := by
    intro z
    simp only [max_def]
    split_ifs <;> linarith
  rw [h1, h1, ← integral_sub (i x) (i y)]
  simp only [e]
  have h2 : Continuous fun z => 2 * Φ0 z := continuous_const.mul continuous_Φ0
  have s := integral_sub (integrable_const (y - x)) ((j y).sub (j x))
  simp only [Pi.sub_apply] at s
  rw [s, integral_const, probReal_univ, one_smul,
    layer (X := fun z : ℝ => z) measurable_id hxy, intervalIntegral.integral_sub
    intervalIntegrable_const (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le hxy] at hr
  show nu.real {z | |z| < r} = 2 * Φ0 r
  rw [nu_abs (hx.trans hr.1), ← Φ0_sub, Φ0_neg]
  ring

/-! ### Normal versions -/

/-- `GG` against the formula for the normal law. -/
theorem GG_le_normal {c : Fin (N + 2) → ℝ} (hc : ∀ j, 0 < c j) {β : ℝ}
    (hβ : ∀ j, others c 0 j ≤ β * √(∑ j, others c 0 j ^ 2)) (hβ' : β ≤ 0.45) {t : ℝ} (ht : 0 ≤ t) :
    GG c t ≤ min 1 (t / c 0) - (hN √(∑ j, others c 0 j ^ 2) |c 0 - t|
      - hN √(∑ j, others c 0 j ^ 2) (c 0 + t)) / (2 * c 0) + 0.09 * β ^ 2 := by
  have h0 := hc 0
  have hc' : ∀ j, 0 < others c 0 j := fun j => hc _
  have hs := norm_pos hc'
  have hq : |c 0 - t| ≤ c 0 + t := abs_le.2 ⟨by linarith, by linarith⟩
  have hd : c 0 + t - |c 0 - t| ≤ 2 * c 0 := by linarith [neg_abs_le (c 0 - t)]
  have hp : 0 ≤ c 0 + t := by linarith
  rw [hN_eq hs, hN_eq hs, ← (sym_nu _).tz_zero h0 ht, GG_window hc ht, ← sub_le_iff_le_add', ← sub_div,
    div_le_iff₀ (by linarith)]
  have h := layer_compare (Key.measurable_lin (others c 0)) (sym_nu √(∑ j, others c 0 j ^ 2)).meas
    (abs_nonneg _) hq fun y hy => prob_le_scaled hc' hβ hβ' hy
  simp only [zero_sub, tz_neg hp, tz_eq hp]
  have := mul_le_mul_of_nonneg_left hd (show 0 ≤ 0.09 * β ^ 2 by positivity)
  linarith

/-- The density against the formula for the normal law. -/
theorem dens_le_normal {b : Fin (m + 3) → ℝ} (hb : ∀ j, 0 < b j) (h : b 1 ≤ b 0) {β : ℝ}
    (hβ : ∀ j, small b j ≤ β * √(∑ j, small b j ^ 2)) (hβ' : β ≤ 0.45) {t : ℝ} (ht : 0 ≤ t) :
    dens b t ≤ (2 * min (2 * b 1) (max (b 0 + b 1 - t) 0)
      + hN √(∑ j, small b j ^ 2) |b 0 + b 1 - t| + hN √(∑ j, small b j ^ 2) (b 0 + b 1 + t)
      - hN √(∑ j, small b j ^ 2) |b 0 - b 1 - t| - hN √(∑ j, small b j ^ 2) (b 0 - b 1 + t))
        / (8 * b 0 * b 1) + 0.14 * β ^ 2 / √(∑ j, small b j ^ 2) := by
  have h0 := hb 0
  have h1 := hb 1
  have hD : ∀ j, 0 < small b j := fun j => hb _
  have hs := norm_pos hD
  have hle := dens_le_scaled hD hβ hβ'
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
      ≤ ∫ x, (gauss (x / s) / s * F x + 0.14 * β ^ 2 / s * F x) := by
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

/-- The density against the normal density. -/
theorem dens_le_gauss {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) {β : ℝ}
    (hβ : ∀ j, b j ≤ β * √(∑ j, b j ^ 2)) (hβ' : β ≤ 0.45) (t : ℝ) :
    dens b t ≤ (gauss (t / √(∑ j, b j ^ 2)) + 0.14 * β ^ 2) / √(∑ j, b j ^ 2) := by
  rw [add_div]
  exact dens_le_scaled hb hβ hβ' t

/-- The density if only the magnitudes but the first are treated as normal. -/
theorem dens_le_Phi {b : Fin (m + 3) → ℝ} (hb : ∀ j, 0 < b j) {β : ℝ}
    (hβ : ∀ j, others b 0 j ≤ β * √(∑ j, others b 0 j ^ 2)) (hβ' : β ≤ 0.45) (t : ℝ) :
    dens b t ≤ (Φ0 ((t + b 0) / √(∑ j, others b 0 j ^ 2))
      - Φ0 ((t - b 0) / √(∑ j, others b 0 j ^ 2))) / (2 * b 0)
        + 0.14 * β ^ 2 / √(∑ j, others b 0 j ^ 2) := by
  have h0 := hb 0
  have hc : ∀ j, 0 < others b 0 j := fun j => hb _
  have hs := norm_pos hc
  have hle := dens_le_scaled hc hβ hβ'
  have h := Key.two_mul_dens hb 0 t
  unfold Key.win at h
  set n := √(∑ j, others b 0 j ^ 2) with hn
  have ig : IntervalIntegrable (fun x => gauss (x / n) / n) volume (t - b 0) (t + b 0) :=
    ((integrable_gauss.comp_div hs.ne').div_const n).intervalIntegrable
  have h2 := intervalIntegral.integral_mono_on (by linarith : t - b 0 ≤ t + b 0)
    (integrable_dens hc).intervalIntegrable (ig.add intervalIntegrable_const) fun x _ => hle x
  rw [intervalIntegral.integral_add ig intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_div, intervalIntegral.integral_comp_div _ hs.ne',
    smul_eq_mul, mul_div_cancel_left₀ _ hs.ne', ← Φ0_sub, ← h] at h2
  rw [← sub_le_iff_le_add, le_div_iff₀ (by linarith)]
  linarith

end Shepp
