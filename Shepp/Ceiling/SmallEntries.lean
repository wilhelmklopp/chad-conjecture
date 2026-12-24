import Shepp.Ceiling.Basic
import Shepp.Ceiling.Swap
import Shepp.Ceiling.Coupling

/-! # Comparison when all entries are small -/

open MeasureTheory Finset
namespace Shepp

variable {m N : ℕ}

namespace SmallEntries

theorem continuous_lin (b : Fin m → ℝ) : Continuous (lin b) := by
  unfold lin; fun_prop

theorem measurable_lin (b : Fin m → ℝ) : Measurable (lin b) := (continuous_lin b).measurable

/-! ### Signs -/

/-- The sign with value `1` at `0`. -/
noncomputable def st (z : ℝ) : ℝ := if 0 ≤ z then 1 else -1

theorem st_mul_abs (z : ℝ) : st z * |z| = z := by
  unfold st
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem st_mul_self (z : ℝ) : st z * z = |z| := by
  unfold st
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem measurable_st : Measurable st :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem abs_st_le (z : ℝ) : ‖st z‖ ≤ 1 := by
  unfold st; split_ifs <;> simp

/-- Changing signs of coordinates preserves the cube. -/
theorem mp_sign (v : Fin m → ℝ) :
    MeasurePreserving (fun (u : Fin m → ℝ) j => st (v j) * u j) (cube m) (cube m) := by
  refine measurePreserving_pi (fun _ => unif) (fun _ => unif) (f := fun j t => st (v j) * t)
    fun j => ?_
  unfold st
  split_ifs
  · simp only [one_mul]; exact MeasurePreserving.id unif
  · simpa using Measure.measurePreserving_neg unif

theorem lin_abs_sign (v u : Fin m → ℝ) :
    lin (fun j => |v j|) (fun j => st (v j) * u j) = lin v u := by
  unfold lin
  refine sum_congr rfl fun j _ => ?_
  show |v j| * (st (v j) * u j) = v j * u j
  rw [mul_comm (st (v j)), mul_left_comm, mul_comm |v j|, st_mul_abs, mul_comm]

theorem real_abs_lin (v : Fin m → ℝ) (h : ℝ) :
    (cube m).real {u | |lin v u| < h} = (cube m).real {u | |lin (fun j => |v j|) u| < h} := by
  have hS : MeasurableSet {u : Fin m → ℝ | |lin (fun j => |v j|) u| < h} :=
    measurableSet_lt (measurable_lin _).abs measurable_const
  rw [measureReal_def, measureReal_def, ← (mp_sign v).measure_preimage hS.nullMeasurableSet]
  simp only [Set.preimage_ofPred_eq, lin_abs_sign]

theorem integral_abs_lin (v : Fin m → ℝ) :
    ∫ u, |lin v u| ∂(cube m) = ∫ u, |lin (fun j => |v j|) u| ∂(cube m) := by
  conv_rhs => rw [← (mp_sign v).map_eq]
  rw [integral_map (mp_sign v).measurable.aemeasurable
    (measurable_lin _).abs.aestronglyMeasurable]
  simp only [lin_abs_sign]

/-! ### Consequences of unimodality -/

theorem dens_le_of_abs_le {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) {x y : ℝ} (h : |x| ≤ |y|) :
    dens b y ≤ dens b x := by
  have habs : ∀ z, dens b |z| = dens b z := fun z => by
    rcases abs_choice z with h | h <;> rw [h]
    exact dens_neg hb z
  rw [← habs x, ← habs y]
  exact dens_antitone hb (Set.mem_Ici.2 (abs_nonneg _)) (Set.mem_Ici.2 (abs_nonneg _)) h

theorem dens_le_zero {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (y : ℝ) : dens b y ≤ dens b 0 :=
  dens_le_of_abs_le hb (by simp)

theorem real_abs_le_le {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) {x : ℝ} (hx : 0 ≤ x) :
    (cube (m + 1)).real {u | |lin b u| ≤ x} ≤ 2 * x * dens b 0 := by
  have h1 : {u : Fin (m + 1) → ℝ | |lin b u| ≤ x} = {u | lin b u ∈ Set.Icc (-x) x} := by
    ext u; simp [abs_le]
  rw [h1, prob_eq_integral_dens hb measurableSet_Icc]
  calc ∫ t in Set.Icc (-x) x, dens b t ≤ ∫ _ in Set.Icc (-x) x, dens b 0 :=
        setIntegral_mono_on (integrable_dens hb).integrableOn (integrableOn_const (by simp))
          measurableSet_Icc fun t _ => dens_le_zero hb t
    _ = 2 * x * dens b 0 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring

theorem le_real_abs_lt {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) {x : ℝ} (hx : 0 ≤ x) :
    2 * x * dens b x ≤ (cube (m + 1)).real {u | |lin b u| < x} := by
  have h1 : {u : Fin (m + 1) → ℝ | |lin b u| < x} = {u | lin b u ∈ Set.Ioo (-x) x} := by
    ext u; simp [abs_lt]
  rw [h1, prob_eq_integral_dens hb measurableSet_Ioo]
  calc 2 * x * dens b x = ∫ _ in Set.Ioo (-x) x, dens b x := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]; ring
    _ ≤ ∫ t in Set.Ioo (-x) x, dens b t :=
        setIntegral_mono_on (integrableOn_const (by simp)) (integrable_dens hb).integrableOn
          measurableSet_Ioo fun t ht => dens_le_of_abs_le hb (by
            rw [abs_of_nonneg hx, abs_le]; exact ⟨ht.1.le, ht.2.le⟩)

theorem real_lt_neg (b : Fin m → ℝ) (x : ℝ) :
    (cube m).real {u | lin b u < -x} = (cube m).real {u | x < lin b u} := by
  have hmp : MeasurePreserving (fun (u : Fin m → ℝ) j => -u j) (cube m) (cube m) :=
    measurePreserving_pi (fun _ => unif) (fun _ => unif) (f := fun _ t => -t)
      fun _ => Measure.measurePreserving_neg unif
  have hS : MeasurableSet {u : Fin m → ℝ | x < lin b u} :=
    measurableSet_lt measurable_const (measurable_lin _)
  rw [measureReal_def, measureReal_def, ← hmp.measure_preimage hS.nullMeasurableSet]
  congr 2
  ext u
  have : lin b (fun j => -u j) = -lin b u := by simp [lin]
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, this]
  exact lt_neg

/-- The two-sided form of `tail_mul_le`. -/
theorem two_tail {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) {x : ℝ} (hx : 0 ≤ x) :
    (1 - (cube (m + 1)).real {u | |lin b u| ≤ x}) * dens b 0 ≤ dens b x := by
  have hS : MeasurableSet {u : Fin (m + 1) → ℝ | |lin b u| ≤ x} :=
    measurableSet_le (measurable_lin _).abs measurable_const
  have h1 : 1 - (cube (m + 1)).real {u | |lin b u| ≤ x}
      ≤ (cube (m + 1)).real {u | x < lin b u} + (cube (m + 1)).real {u | lin b u < -x} := by
    rw [← probReal_compl_eq_one_sub hS]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro u hu
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, lt_abs] at hu
    rcases hu with h | h
    · exact Or.inl h
    · exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)
  rw [real_lt_neg] at h1
  have h2 := tail_mul_le hb hx
  have h3 := mul_le_mul_of_nonneg_right h1 (dens_nonneg hb 0)
  linarith

/-- Leaving out one entry changes the density at `0` little. -/
theorem dens_others_le {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (j : Fin (m + 2)) :
    dens (others b j) 0 * (1 - 2 * b j * dens b 0) ≤ dens b 0 := by
  have hb' : ∀ l, 0 < others b j l := fun l => hb _
  have hj := hb j
  have h1 := dens_eq (m := m + 1) (by omega) hb j 0
  simp only [zero_sub, abs_neg] at h1
  have h2 : (cube (m + 1)).real {u | |lin (others b j) u| ≤ b j} = 2 * b j * dens b 0 := by
    rw [h1]; field_simp
  have h3 := two_tail hb' hj.le
  rw [h2] at h3
  have h4 : 2 * b j * dens (others b j) (b j) ≤ 2 * b j * dens b 0 := by
    rw [← h2]
    exact (le_real_abs_lt hb' hj.le).trans (measureReal_mono fun u hu => (Set.mem_ofPred_eq ▸ hu : _ < _).le)
  have h5 := le_of_mul_le_mul_left h4 (by linarith)
  linarith

/-! ### The first absolute moment -/

/-- The kernel from integrating out one coordinate. -/
noncomputable def ker (b x : ℝ) : ℝ := (Set.Icc (-b) b).indicator (fun x => 1 - (x / b) ^ 2) x

theorem ker_nonneg {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 ≤ ker b x := by
  refine Set.indicator_nonneg (fun x hx => ?_) x
  have : |x / b| ≤ 1 := by rw [abs_div, abs_of_pos hb, div_le_one hb, abs_le]; exact hx
  have := (sq_le_one_iff_abs_le_one (x / b)).2 this
  linarith

theorem measurable_ker (b : ℝ) : Measurable (ker b) :=
  Measurable.indicator (by fun_prop) measurableSet_Icc

theorem integrable_ker (b : ℝ) : Integrable (ker b) := by
  refine (integrable_indicator_iff measurableSet_Icc).2 ?_
  exact ContinuousOn.integrableOn_Icc (by fun_prop)

theorem integral_ker {b : ℝ} (hb : 0 < b) : ∫ x, ker b x = 4 / 3 * b := by
  have h0 : ∫ x, ker b x = ∫ x in Set.Icc (-b) b, (1 - (x / b) ^ 2) :=
    integral_indicator measurableSet_Icc
  rw [h0, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have h : ∀ x ∈ Set.uIcc (-b) b, HasDerivAt (fun x => x - x ^ 3 / (3 * b ^ 2)) (1 - (x / b) ^ 2) x := by
    intro x _
    have h1 := (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const (3 * b ^ 2))
    refine h1.congr_deriv ?_
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring

/-- The law of `lin b` is dominated by a multiple of Lebesgue measure. -/
theorem map_lin_le {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) :
    (cube (m + 1)).map (lin b) ≤ ENNReal.ofReal (dens b 0) • volume := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply (measurable_lin b) hs, smul_apply, smul_eq_mul]
  by_cases hv : volume s = ⊤
  · rcases (dens_nonneg hb 0).eq_or_lt with h0 | h0
    · have hz : (cube (m + 1)).real {u | lin b u ∈ s} = 0 := by
        rw [prob_eq_integral_dens hb hs]
        have : ∀ x, dens b x = 0 := fun x =>
          le_antisymm ((dens_le_zero hb x).trans h0.symm.le) (dens_nonneg hb x)
        simp [this]
      have := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hz
      exact (le_of_eq this).trans zero_le
    · rw [hv, ENNReal.mul_top (by simpa using h0)]
      exact le_top
  · have h1 : (cube (m + 1)).real {u | lin b u ∈ s} ≤ dens b 0 * volume.real s := by
      rw [prob_eq_integral_dens hb hs]
      calc ∫ t in s, dens b t ≤ ∫ _ in s, dens b 0 :=
            setIntegral_mono_on (integrable_dens hb).integrableOn (integrableOn_const hv)
              hs fun t _ => dens_le_zero hb t
        _ = dens b 0 * volume.real s := by rw [setIntegral_const, smul_eq_mul]; ring
    have h2 : (cube (m + 1)) (lin b ⁻¹' s) = ENNReal.ofReal ((cube (m + 1)).real {u | lin b u ∈ s}) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    rw [h2]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (dens_nonneg hb 0), ofReal_measureReal hv]

theorem integral_ker_lin_le {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) {a : ℝ} (ha : 0 < a) :
    ∫ u, ker a (lin b u) ∂(cube (m + 1)) ≤ dens b 0 * (4 / 3 * a) := by
  rw [← integral_map (f := ker a) (measurable_lin b).aemeasurable
    (measurable_ker a).aestronglyMeasurable]
  refine (integral_mono_measure (map_lin_le hb) (ae_of_all _ (ker_nonneg ha))
    ((integrable_ker a).smul_measure ENNReal.ofReal_ne_top)).trans (le_of_eq ?_)
  rw [integral_smul_measure, integral_ker ha, ENNReal.toReal_ofReal (dens_nonneg hb 0),
    smul_eq_mul]

theorem integrable_id_unif : Integrable (fun t : ℝ => t) unif := by
  refine Integrable.smul_measure ?_ (by simp)
  exact continuous_id.continuousOn.integrableOn_Icc

theorem integral_unif (f : ℝ → ℝ) : ∫ t, f t ∂unif = 1 / 2 * ∫ t in (-1)..1, f t := by
  rw [unif, integral_smul_measure, intervalIntegral.integral_of_le (by norm_num),
    integral_Icc_eq_integral_Ioc, smul_eq_mul]
  norm_num

/-- `∫ t * sgn (t - r)` over `[-1, 1]`. -/
theorem integral_mul_st (r : ℝ) :
    ∫ t in (-1 : ℝ)..1, t * st (t - r) = ((1 + r) * |1 - r| + (1 - r) * |-1 - r|) / 2 := by
  have hi : IntervalIntegrable (fun t : ℝ => t * st (t - r)) volume (-1) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 ?_
    have h1 : IntegrableOn (fun t : ℝ => t) (Set.Ioc (-1) 1) :=
      (continuous_id.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact Integrable.mul_bdd (c := 1) h1
      (measurable_st.comp (measurable_id.sub_const r)).aestronglyMeasurable
      (ae_of_all _ fun t => abs_st_le _)
  have h := integral_eq_of_hasDerivAt_off_countable (fun t : ℝ => (t + r) * |t - r| / 2)
    (fun t => t * st (t - r)) (a := -1) (b := 1) (Set.countable_singleton r)
    (by fun_prop) ?_ hi
  · rw [h]; ring
  · rintro t ⟨_, ht⟩
    have ht : t ≠ r := ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have h1 : HasDerivAt (fun t : ℝ => (t + r) * (r - t) / 2) (t * st (t - r)) t := by
        have : st (t - r) = -1 := ite_eq_right (by linarith)
        rw [this]
        refine ((((hasDerivAt_id' t).add_const r).mul
          ((hasDerivAt_id' t).const_sub r)).div_const 2).congr_deriv ?_
        ring
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hlt] with s hs
      rw [abs_of_neg (by linarith)]; ring
    · have h1 : HasDerivAt (fun t : ℝ => (t + r) * (t - r) / 2) (t * st (t - r)) t := by
        have : st (t - r) = 1 := ite_eq_left (by linarith)
        rw [this]
        refine ((((hasDerivAt_id' t).add_const r).mul
          ((hasDerivAt_id' t).sub_const r)).div_const 2).congr_deriv ?_
        ring
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgt] with s hs
      rw [abs_of_pos (by linarith)]

theorem integral_coord_le {b : ℝ} (hb : 0 < b) (R : ℝ) :
    ∫ t, t * st (b * t + R) ∂unif ≤ 1 / 2 * ker b R := by
  have h0 : ∀ t, st (b * t + R) = st (t - -(R / b)) := by
    intro t
    have : b * t + R = b * (t - -(R / b)) := by field_simp; ring
    unfold st
    rw [this]
    simp only [mul_nonneg_iff_of_pos_left hb]
  simp only [h0]
  rw [integral_unif, integral_mul_st]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold ker
  by_cases h : R ∈ Set.Icc (-b) b
  · rw [Set.indicator_of_mem h]
    have h1 : -1 ≤ R / b := by rw [le_div_iff₀ hb]; linarith [h.1]
    have h2 : R / b ≤ 1 := by rw [div_le_one hb]; exact h.2
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    apply le_of_eq; ring
  · rw [Set.indicator_of_notMem h]
    have h' : R / b < -1 ∨ 1 < R / b := by
      rw [div_lt_iff₀ hb, one_lt_div hb]
      by_contra hc
      push Not at hc
      exact h ⟨by linarith [hc.1], hc.2⟩
    rcases h' with h1 | h1
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      apply le_of_eq; ring
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      apply le_of_eq; ring

theorem integrable_coord (b : Fin m → ℝ) (j : Fin m) :
    Integrable (fun u => u j * st (lin b u)) (cube m) :=
  Integrable.mul_bdd (c := 1) (integrable_comp_eval (μ := fun _ : Fin m => unif) integrable_id_unif)
    (measurable_st.comp (measurable_lin b)).aestronglyMeasurable (ae_of_all _ fun _ => abs_st_le _)

/-- Splitting off one coordinate of the cube. -/
theorem mp_split (j : Fin (m + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j) (cube (m + 1))
      (unif.prod (cube m)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unif) j

theorem split_apply (j : Fin (m + 1)) (u : Fin (m + 1) → ℝ) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j u
      = (u j, fun l => u (j.succAbove l)) := rfl

theorem lin_split (b u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    lin b u = b j * u j + lin (others b j) fun l => u (j.succAbove l) := by
  unfold lin others
  rw [Fin.sum_univ_succAbove _ j]

theorem integrable_ker_lin {a : ℝ} (ha : 0 < a) (b : Fin m → ℝ) :
    Integrable (fun u => 1 / 2 * ker a (lin b u)) (cube m) := by
  refine Integrable.const_mul ?_ _
  refine Integrable.of_bound (C := 1)
    ((measurable_ker _).comp (measurable_lin _)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (ker_nonneg ha _)]
  unfold ker
  refine Set.indicator_apply_le' (fun _ => ?_) (fun _ => zero_le_one)
  have := sq_nonneg (lin b u / a)
  linarith

/-- The integrand `u j * sgn (lin b u)` in split coordinates. -/
noncomputable def splitFun (b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (p : ℝ × (Fin m → ℝ)) : ℝ :=
  p.1 * st (b j * p.1 + lin (others b j) p.2)

theorem splitFun_apply (b u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    splitFun b j (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j u)
      = u j * st (lin b u) := by
  rw [split_apply, lin_split b u j, splitFun]

theorem integrable_splitFun (b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    Integrable (splitFun b j) (unif.prod (cube m)) := by
  refine ((mp_split j).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 ?_
  exact (integrable_coord b j).congr (ae_of_all _ fun u => (splitFun_apply b u j).symm)

theorem integral_coord_eq (b : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    ∫ u, u j * st (lin b u) ∂(cube (m + 1))
      = ∫ u, ∫ t, splitFun b j (t, u) ∂unif ∂(cube m) := by
  rw [← integral_prod_symm _ (integrable_splitFun b j), ← (mp_split j).integral_comp']
  simp only [splitFun_apply]

theorem integral_coord_ker {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (j : Fin (m + 1)) :
    ∫ u, u j * st (lin b u) ∂(cube (m + 1))
      ≤ ∫ u, 1 / 2 * ker (b j) (lin (others b j) u) ∂(cube m) := by
  have hle : ∀ u, ∫ t, splitFun b j (t, u) ∂unif ≤ 1 / 2 * ker (b j) (lin (others b j) u) := by
    intro u
    simp only [splitFun]
    exact integral_coord_le (hb j) _
  have hi : Integrable (fun u => ∫ t, splitFun b j (t, u) ∂unif) (cube m) :=
    (integrable_splitFun b j).integral_prod_right
  rw [integral_coord_eq]
  exact integral_mono hi (integrable_ker_lin (hb j) (others b j)) hle

theorem integral_coord_lin_le {b : Fin (m + 1 + 1) → ℝ} (hb : ∀ j, 0 < b j)
    (j : Fin (m + 1 + 1)) :
    ∫ u, u j * st (lin b u) ∂(cube (m + 1 + 1)) ≤ 2 / 3 * b j * dens (others b j) 0 := by
  have hb' : ∀ l, 0 < others b j l := fun l => hb _
  refine (integral_coord_ker hb j).trans ?_
  rw [integral_const_mul]
  have := integral_ker_lin_le hb' (hb j)
  linarith

end SmallEntries

open SmallEntries

/-- `E |∑ b j * u j|` against the density at `0`, by integration by parts. -/
theorem integral_abs_lin_le (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) {ρ : ℝ}
    (hρ : ∀ j, b j ≤ ρ) (hsmall : 2 * ρ * dens b 0 < 1) :
    ∫ u, |lin b u| ∂(cube (m + 1))
      ≤ 2 / 3 * dens b 0 * ∑ j, b j ^ 2 / (1 - 2 * ρ * dens b 0) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : ∀ u, |lin b u| = ∑ j, b j * (u j * st (lin b u)) := by
    intro u
    rw [← st_mul_self (lin b u)]
    conv_lhs => rw [mul_comm, lin, sum_mul]
    exact sum_congr rfl fun j _ => by rw [mul_assoc]; rfl
  simp only [h1]
  rw [integral_finsetSum _ fun j _ => (integrable_coord b j).const_mul _, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  have hj := hb j
  have hpos : 0 < 1 - 2 * ρ * dens b 0 := by linarith
  have h2 : dens (others b j) 0 ≤ dens b 0 / (1 - 2 * ρ * dens b 0) := by
    rw [le_div_iff₀ hpos]
    refine le_trans ?_ (dens_others_le hb j)
    refine mul_le_mul_of_nonneg_left ?_ (dens_nonneg (fun l => hb _) 0)
    have := mul_le_mul_of_nonneg_right (hρ j) (dens_nonneg hb 0)
    linarith
  calc b j * ∫ u, u j * st (lin b u) ∂(cube (m + 1 + 1))
      ≤ b j * (2 / 3 * b j * dens (others b j) 0) :=
        mul_le_mul_of_nonneg_left (integral_coord_lin_le hb j) hj.le
    _ ≤ b j * (2 / 3 * b j * (dens b 0 / (1 - 2 * ρ * dens b 0))) := by gcongr
    _ = 2 / 3 * dens b 0 * (b j ^ 2 / (1 - 2 * ρ * dens b 0)) := by ring

namespace SmallEntries

/-! ### Permutations -/

theorem sum_wt (σ : Equiv.Perm (Fin m)) : ∑ j, wt σ j = 0 := by
  unfold wt
  rw [← sum_div, Equiv.sum_comp σ (fun j : Fin m => 2 * ((j : ℕ) : ℝ) + 1 - m)]
  have h : ∀ n : ℕ, ∑ i ∈ range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 2 * (i : ℝ) + 1 - m) m, sum_sub_distrib, h]
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [sq, sub_self, zero_div]

theorem PD_le_one (v : Fin m → ℝ) : PD v ≤ 1 := by
  unfold PD avgPerm
  rw [div_le_one (by exact_mod_cast m.factorial_pos)]
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun σ _ => by split_ifs <;> norm_num).trans ?_
  simp [Fintype.card_perm]

theorem mul_avgPerm (c : ℝ) (F : Equiv.Perm (Fin m) → ℝ) :
    c * avgPerm F = avgPerm fun σ => c * F σ := by
  unfold avgPerm; rw [← mul_sum, mul_div_assoc]

theorem avgPerm_nonneg {F : Equiv.Perm (Fin m) → ℝ} (h : ∀ σ, 0 ≤ F σ) : 0 ≤ avgPerm F :=
  div_nonneg (sum_nonneg fun σ _ => h σ) (Nat.cast_nonneg _)

/-! ### The estimate in terms of `q = m ^ (-1/24)` -/

theorem lower_arith {q M h P : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 20) (hM0 : 0 ≤ M) (hM : M ≤ 2)
    (h0 : 0 ≤ h) (hh : h ≤ q ^ 4) (hP : 2 * h * ((1 - 2 * h * M) * M) ≤ P) :
    2 * M * h - 16 * (h * q) ≤ P := by
  have h1 : h ≤ q := hh.trans (pow_le_of_le_one hq0.le (by linarith) (by norm_num))
  have h2 : h * h ≤ h * q := mul_le_mul_of_nonneg_left h1 h0
  have h3 : M * M ≤ 4 := by nlinarith
  have h4 : (h * h) * (M * M) ≤ (h * q) * 4 :=
    mul_le_mul h2 h3 (mul_nonneg hM0 hM0) (by positivity)
  nlinarith

theorem upper_arith {q M h d F : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 20) (hM0 : 0 ≤ M) (hM : M ≤ 2)
    (h0 : 0 ≤ h) (hd0 : 1 / 2 ≤ d) (hd : 1 - 2 * q ^ 9 ≤ d ^ 2) (hF0 : 0 ≤ F)
    (hF : d * F ≤ 2 / 3 * M * (1 + q) + 2 * q ^ 12) :
    (1 + 2 * q) * (3 * (1 + q ^ 24) * F) * (h / d + 6 * q ^ 31)
      ≤ 2 * M * h + 100 * (h * q + q ^ 13) := by
  have hdp : 0 < d := by linarith
  have hq1 : q ≤ 1 := by linarith
  have p9 : q ^ 9 ≤ q / 100 := by
    have : q ^ 8 ≤ (1 / 20) ^ 8 := pow_le_pow_left₀ hq0.le hq 8
    have h2 : q ^ 9 = q * q ^ 8 := by ring
    rw [h2]; nlinarith
  have p24 : q ^ 24 ≤ q := pow_le_of_le_one hq0.le hq1 (by norm_num)
  have p12 : q ^ 12 ≤ q := pow_le_of_le_one hq0.le hq1 (by norm_num)
  have p31 : 12 * q ^ 31 ≤ q ^ 13 := by
    have h1 : q ^ 18 ≤ (1 / 20) ^ 18 := pow_le_pow_left₀ hq0.le hq 18
    have h2 : q ^ 31 = q ^ 13 * q ^ 18 := by ring
    have h3 : 0 < q ^ 13 := by positivity
    rw [h2]; nlinarith
  have a1 : h / d ^ 2 ≤ h * (1 + q) := by
    rw [div_le_iff₀ (by positivity), mul_assoc]
    refine le_mul_of_one_le_right h0 ?_
    have : (1 + q) * (1 - 2 * q ^ 9) ≤ (1 + q) * d ^ 2 :=
      mul_le_mul_of_nonneg_left hd (by linarith)
    nlinarith
  have a2 : 6 * q ^ 31 / d ≤ q ^ 13 := by
    rw [div_le_iff₀ hdp]
    have : 0 < q ^ 13 := by positivity
    nlinarith
  have a3 : (1 + 2 * q) * (1 + q ^ 24) ≤ 1 + 4 * q := by nlinarith [pow_pos hq0 24]
  have e1 : (1 + 2 * q) * (3 * (1 + q ^ 24) * F) * (h / d + 6 * q ^ 31)
      = ((1 + 2 * q) * (1 + q ^ 24)) * ((3 * (d * F)) * (h / d ^ 2 + 6 * q ^ 31 / d)) := by
    field_simp
  have b1 : 3 * (d * F) ≤ 2 * M * (1 + q) + 6 * q ^ 12 := by linarith
  have b2 : (3 * (d * F)) * (h / d ^ 2 + 6 * q ^ 31 / d)
      ≤ (2 * M * (1 + q) + 6 * q ^ 12) * (h * (1 + q) + q ^ 13) :=
    mul_le_mul b1 (add_le_add a1 a2) (by positivity) (by positivity)
  have hhq : 0 ≤ h * q := by positivity
  have q13 : 0 < q ^ 13 := by positivity
  have b3 : (2 * M * (1 + q) + 6 * q ^ 12) * (h * (1 + q) + q ^ 13)
      ≤ 2 * M * h + (24 * (h * q) + 18 * q ^ 13) := by
    have c1 : 2 * M * h * (1 + q) ^ 2 ≤ 2 * M * h + 12 * (h * q) := by
      have : (1 + q) ^ 2 ≤ 1 + 3 * q := by nlinarith
      have h5 : 2 * M * h * (1 + q) ^ 2 ≤ 2 * M * h * (1 + 3 * q) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      have h6 : M * (h * q) ≤ 2 * (h * q) := mul_le_mul_of_nonneg_right hM hhq
      nlinarith
    have c2 : 2 * M * (1 + q) * q ^ 13 ≤ 8 * q ^ 13 := by
      refine mul_le_mul_of_nonneg_right ?_ q13.le
      nlinarith
    have c3 : 6 * q ^ 12 * (h * (1 + q)) ≤ 12 * (h * q) := by
      have : q ^ 12 * h ≤ q * h := mul_le_mul_of_nonneg_right p12 h0
      have h7 : 6 * q ^ 12 * (h * (1 + q)) = 6 * (q ^ 12 * h) * (1 + q) := by ring
      rw [h7]
      calc 6 * (q ^ 12 * h) * (1 + q) ≤ 6 * (q * h) * 2 :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
        _ = 12 * (h * q) := by ring
    have c4 : 6 * q ^ 12 * q ^ 13 ≤ 6 * q ^ 13 :=
      mul_le_mul_of_nonneg_right (by linarith) q13.le
    nlinarith
  rw [e1]
  calc ((1 + 2 * q) * (1 + q ^ 24)) * ((3 * (d * F)) * (h / d ^ 2 + 6 * q ^ 31 / d))
      ≤ (1 + 4 * q) * (2 * M * h + (24 * (h * q) + 18 * q ^ 13)) :=
        mul_le_mul a3 (b2.trans b3) (by positivity) (by positivity)
    _ ≤ 2 * M * h + 100 * (h * q + q ^ 13) := by
        have h6 : M * (h * q) ≤ 2 * (h * q) := mul_le_mul_of_nonneg_right hM hhq
        have h8 : q * (h * q) ≤ 1 / 20 * (h * q) := mul_le_mul_of_nonneg_right hq hhq
        have h9 : q * q ^ 13 ≤ 1 / 20 * q ^ 13 := mul_le_mul_of_nonneg_right hq q13.le
        nlinarith

/-- Centring and scaling. -/
theorem exists_center (hm : 1 ≤ m) (v : Fin m → ℝ) {d : ℝ} (hd : 0 < d)
    (hd2 : d ^ 2 = ∑ j, v j ^ 2 - (∑ j, v j) ^ 2 / m) :
    ∃ x : Fin m → ℝ, (∀ j, x j = (v j - (∑ l, v l) / m) / d) ∧ ∑ j, x j = 0 ∧ ∑ j, x j ^ 2 = 1 ∧
      ∀ σ, lin v (wt σ) = d * lin x (wt σ) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  refine ⟨fun j => (v j - (∑ l, v l) / m) / d, fun _ => rfl, ?_, ?_, fun σ => ?_⟩
  · rw [← sum_div, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hm0, sub_self, zero_div]
  · simp only [div_pow]
    rw [← sum_div, div_eq_one_iff_eq (by positivity), hd2]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · have h1 : d * lin (fun j => (v j - (∑ l, v l) / m) / d) (wt σ)
        = ∑ j, (v j * wt σ j - (∑ l, v l) / m * wt σ j) := by
      unfold lin
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      field_simp
    rw [h1, sum_sub_distrib, ← mul_sum, sum_wt, mul_zero, sub_zero]
    rfl

theorem lower_bound {k : ℕ} (v : Fin (k + 1) → ℝ) (hv : ∀ j, v j ≠ 0) :
    2 * |∑ j, v j| * ((1 - 2 * |∑ j, v j| * dens (fun j => |v j|) 0) * dens (fun j => |v j|) 0)
      ≤ PC v := by
  have hb : ∀ j, 0 < |v j| := fun j => abs_pos.2 (hv j)
  have h0 := abs_nonneg (∑ j, v j)
  unfold PC
  rw [real_abs_lin]
  refine le_trans ?_ (le_real_abs_lt hb h0)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (two_tail hb h0)
  refine mul_le_mul_of_nonneg_right ?_ (dens_nonneg hb 0)
  linarith [real_abs_le_le hb h0]

theorem main_case : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : Fin (k + 1) → ℝ) (q : ℝ), 5 ≤ k → 0 < q →
    q ≤ 1 / 20 → q ^ 24 = 1 / ((k + 1 : ℕ) : ℝ) → (∀ j, v j ≠ 0) → (∀ j, |v j| ≤ q ^ 7) →
    1 - q ^ 9 ≤ ∑ j, v j ^ 2 → ∑ j, v j ^ 2 ≤ 1 → |∑ j, v j| ≤ q ^ 4 →
    PD v ≤ PC v + C * (|∑ j, v j| * q + q ^ 13) := by
  obtain ⟨C₀, hC₀⟩ := exists_swap_bound
  refine ⟨9 * |C₀| + 200, by positivity, ?_⟩
  intro k v q hk hq0 hq hqm hv hv7 hD1 hD2 hT
  have hb : ∀ j, 0 < |v j| := fun j => abs_pos.2 (hv j)
  have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  set h := |∑ j, v j| with hh
  have h0 : 0 ≤ h := abs_nonneg _
  set D := ∑ j, v j ^ 2 with hD
  set M := dens (fun j => |v j|) 0 with hMdef
  have hM0 : 0 ≤ M := dens_nonneg hb 0
  have hq1 : q ≤ 1 := by linarith
  have p7 : q ^ 7 ≤ q / 100 := by
    have h1 : q ^ 6 ≤ (1 / 20) ^ 6 := pow_le_pow_left₀ hq0.le hq 6
    have h2 : q ^ 7 = q * q ^ 6 := by ring
    rw [h2]; nlinarith
  have p9 : q ^ 9 ≤ q ^ 7 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
  have p7' : 0 < q ^ 7 := by positivity
  -- the density at zero
  have hM : M ≤ 2 := by
    have h1 := dens_le hb 0
    have h2 : ∑ l, |v l| ^ 2 = D := by simp only [sq_abs]; rfl
    rw [h2] at h1
    have h3 : 1 / 2 ≤ √D := Real.le_sqrt_of_sq_le (by nlinarith)
    have h4 : M * (1 / 2) ≤ M * √D := mul_le_mul_of_nonneg_left h3 hM0
    linarith
  -- the scale
  have hT2 : h ^ 2 / ((k + 1 : ℕ) : ℝ) ≤ q ^ 9 := by
    have h1 : h ^ 2 ≤ 1 := by
      have : h ≤ 1 := hT.trans (pow_le_one₀ hq0.le hq1)
      nlinarith
    have h2 : h ^ 2 / ((k + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by gcongr
    rw [← hqm] at h2
    exact h2.trans (pow_le_pow_of_le_one hq0.le hq1 (by norm_num))
  have hTsq : (∑ j, v j) ^ 2 = h ^ 2 := (sq_abs _).symm
  set d := √(D - (∑ j, v j) ^ 2 / ((k + 1 : ℕ) : ℝ)) with hd
  have hdge : 1 - 2 * q ^ 9 ≤ D - (∑ j, v j) ^ 2 / ((k + 1 : ℕ) : ℝ) := by
    rw [hTsq]; linarith
  have hd2 : d ^ 2 = D - (∑ j, v j) ^ 2 / ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by linarith)
  have hd0 : 1 / 2 ≤ d := Real.le_sqrt_of_sq_le (by linarith)
  have hdp : 0 < d := by linarith
  obtain ⟨x, hx, hx0, hx1, hxl⟩ := exists_center (by omega) v hdp hd2
  -- entries of x
  have hxA : ∀ j, |x j| ≤ 3 * q ^ 7 := by
    intro j
    rw [hx, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    have h1 : |v j - (∑ l, v l) / ((k + 1 : ℕ) : ℝ)| ≤ |v j| + |(∑ l, v l) / ((k + 1 : ℕ) : ℝ)| :=
      abs_sub _ _
    have h2 : |(∑ l, v l) / ((k + 1 : ℕ) : ℝ)| ≤ q ^ 7 / 2 := by
      rw [abs_div, abs_of_pos hNpos, ← hh, div_eq_mul_one_div, ← hqm]
      have h3 : h ≤ 1 := hT.trans (pow_le_one₀ hq0.le hq1)
      have h4 : q ^ 24 = q ^ 7 * q ^ 17 := by ring
      have h5 : q ^ 17 ≤ q := pow_le_of_le_one hq0.le hq1 (by norm_num)
      calc h * q ^ 24 ≤ 1 * q ^ 24 := by gcongr
        _ = q ^ 7 * q ^ 17 := by ring
        _ ≤ q ^ 7 * (1 / 2) := by gcongr; linarith
        _ = q ^ 7 / 2 := by ring
    have h6 := hv7 j
    nlinarith
  -- the mean absolute value
  set F := avgPerm fun σ => |lin x (wt σ)| with hF
  have hF0 : 0 ≤ F := avgPerm_nonneg fun σ => abs_nonneg _
  have hdF : d * F = avgPerm fun σ => |lin v (wt σ)| := by
    rw [hF, mul_avgPerm]
    congr 1
    funext σ
    rw [hxl, abs_mul, abs_of_pos hdp]
  have hint : ∫ u, |lin v u| ∂(cube (k + 1)) ≤ 2 / 3 * M * (1 + q) := by
    rw [integral_abs_lin]
    have hy : 2 * q ^ 7 * M ≤ 4 * q ^ 7 := by nlinarith
    refine (integral_abs_lin_le (by omega) hb hv7 (by rw [← hMdef]; linarith)).trans ?_
    rw [← hMdef]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_div]
    simp only [sq_abs]
    rw [← hD, div_le_iff₀ (by linarith)]
    nlinarith
  have hF1 : d * F ≤ 2 / 3 * M * (1 + q) + 2 * q ^ 12 := by
    rw [hdF]
    refine (avg_abs_le (by omega) v).trans (add_le_add hint ?_)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← hD, hTsq, div_eq_mul_one_div, ← hqm]
    have h1 : h ^ 2 ≤ 1 := by
      have : h ≤ 1 := hT.trans (pow_le_one₀ hq0.le hq1)
      nlinarith
    calc 2 * (D + h ^ 2) * q ^ 24 ≤ 4 * q ^ 24 := by gcongr; linarith
      _ = (2 * q ^ 12) ^ 2 := by ring
  -- the swap bound
  have hswap := hC₀ (k + 1) x (3 * q ^ 7) (h / d) q (by omega) hx0 hx1 hxA (by positivity) hq0
    (by linarith)
  have hPD : PD v ≤ (1 + 2 * q) * (3 * (1 + q ^ 24) * F) * (h / d + 6 * q ^ 31)
      + 9 * |C₀| * q ^ 13 := by
    have e1 : PD v = avgPerm (fun σ => by classical exact if |lin x (wt σ)| < h / d then 1 else 0) := by
      unfold PD
      congr 1
      funext σ
      have : |lin v (wt σ)| < |∑ j, v j| ↔ |lin x (wt σ)| < h / d := by
        rw [hxl, abs_mul, abs_of_pos hdp, lt_div_iff₀ hdp, mul_comm, ← hh]
      simp only [this]
    rw [e1]
    refine (le_of_eq ?_).trans (hswap.trans (add_le_add ?_ ?_))
    · congr!
    · rw [← hqm]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have h1 : q ^ 24 * ((k + 1 : ℕ) : ℝ) = 1 := by rw [hqm]; field_simp
      have h2 : 6 * q ^ 31 * (((k + 1 : ℕ) : ℝ) + 1) = 6 * q ^ 7 * (q ^ 24 * ((k + 1 : ℕ) : ℝ)) + 6 * q ^ 31 := by
        ring
      rw [h2, h1]
      have : 0 < q ^ 31 := by positivity
      linarith
    · have h1 : C₀ * (3 * q ^ 7) ^ 2 / q = 9 * C₀ * q ^ 13 := by field_simp; ring
      rw [h1]
      have := le_abs_self C₀
      gcongr
  have hup := upper_arith hq0 hq hM0 hM h0 hd0 (hdge.trans hd2.ge) hF0 hF1
  have hlow := lower_arith hq0 hq hM0 hM h0 hT (lower_bound v hv)
  have q13 : 0 < q ^ 13 := by positivity
  have hhq : 0 ≤ h * q := by positivity
  have := mul_nonneg (abs_nonneg C₀) hhq
  nlinarith

end SmallEntries

theorem exists_small_bound : ∃ C : ℝ, ∀ (m : ℕ) (v : Fin m → ℝ), 1 ≤ m → (∀ j, v j ≠ 0) →
    (∀ j, |v j| ≤ (m : ℝ) ^ (-(7 / 24) : ℝ)) → 1 - (m : ℝ) ^ (-(2 / 5) : ℝ) ≤ ∑ j, v j ^ 2 →
    ∑ j, v j ^ 2 ≤ 1 → |∑ j, v j| ≤ (m : ℝ) ^ (-(1 / 5) : ℝ) →
    PD v ≤ PC v + C * (|∑ j, v j| * (m : ℝ) ^ (-(1 / 24) : ℝ) + (m : ℝ) ^ (-(13 / 24) : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := main_case
  refine ⟨C + 20 ^ 13, ?_⟩
  intro m v hm hv hv7 hD1 hD2 hT
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set q := (m : ℝ) ^ (-(1 / 24) : ℝ) with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hm0 _
  have hpow : ∀ n : ℕ, q ^ n = (m : ℝ) ^ (-(n / 24) : ℝ) := by
    intro n
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    congr 1; ring
  have e13 : (m : ℝ) ^ (-(13 / 24) : ℝ) = q ^ 13 := by rw [hpow]; norm_num
  have e7 : (m : ℝ) ^ (-(7 / 24) : ℝ) = q ^ 7 := by rw [hpow]; norm_num
  have e24 : q ^ 24 = 1 / (m : ℝ) := by
    rw [hpow, one_div, ← Real.rpow_neg_one]; norm_num
  have e9 : (m : ℝ) ^ (-(2 / 5) : ℝ) ≤ q ^ 9 := by
    rw [hpow]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have e4 : (m : ℝ) ^ (-(1 / 5) : ℝ) ≤ q ^ 4 := by
    rw [hpow]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  rw [e13]
  have hterm : 0 ≤ |∑ j, v j| * q := by positivity
  have q13 : 0 < q ^ 13 := by positivity
  rcases le_or_gt q (1 / 20) with hq | hq
  · have hm6 : 6 ≤ m := by
      by_contra hlt
      have h1 : (m : ℝ) ≤ 5 := by exact_mod_cast (by omega : m ≤ 5)
      have h2 : q ^ 24 ≤ (1 / 20) ^ 24 := pow_le_pow_left₀ hq0.le hq 24
      have h3 : 1 / (5 : ℝ) ≤ 1 / m := one_div_le_one_div_of_le hm0 h1
      rw [e24] at h2
      norm_num at h2 h3
      linarith
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := hC k v q (by omega) hq0 hq e24 hv (fun j => (hv7 j).trans e7.le) (by linarith) hD2
      (hT.trans e4)
    refine h.trans ?_
    gcongr
    linarith [show (0 : ℝ) < 20 ^ 13 by positivity]
  · have h1 : (1 / 20) ^ 13 ≤ q ^ 13 := pow_le_pow_left₀ (by norm_num) hq.le 13
    have h2 : 0 ≤ PC v := measureReal_nonneg
    have h3 : 1 ≤ 20 ^ 13 * q ^ 13 := by
      calc (1 : ℝ) = 20 ^ 13 * (1 / 20) ^ 13 := by norm_num
        _ ≤ _ := by gcongr
    have h4 : 20 ^ 13 * q ^ 13 ≤ (C + 20 ^ 13) * (|∑ j, v j| * q + q ^ 13) := by
      gcongr <;> linarith
    linarith [PD_le_one v]

end Shepp
