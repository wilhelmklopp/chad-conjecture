import Shepp.Hull.Few

/-!
# Integrals of the tail

`U μ b z` and `V μ b z` are the integrals of the tail `T μ` and of its square from `z` to `b`.
-/

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace Shepp.Hull

variable {n : ℕ}

noncomputable def U (μ : Measure ℝ) (b z : ℝ) : ℝ := ∫ w in z..b, T μ w
noncomputable def V (μ : Measure ℝ) (b z : ℝ) : ℝ := ∫ w in z..b, T μ w ^ 2

theorem prod_le_exp {t : Fin (n + 1) → ℝ} (h1 : ∀ l, t l ≤ 1) {θ : ℝ}
    {i j : Fin (n + 1)} (hij : i ≠ j) (hi : t i ≤ θ) (hj : t j ≤ θ) :
    ∏ l ∈ (univ.erase i).erase j, (1 - t l) ≤ Real.exp (2 * θ) * Real.exp (-∑ l, t l) := by
  have h2 : ∏ l ∈ (univ.erase i).erase j, (1 - t l)
      ≤ ∏ l ∈ (univ.erase i).erase j, Real.exp (-t l) :=
    Finset.prod_le_prod₀ (fun l _ => sub_nonneg.2 (h1 l)) (fun l _ => by
      linarith [Real.add_one_le_exp (-t l)])
  refine h2.trans ?_
  rw [← Real.exp_sum, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e1 := add_sum_erase univ t (mem_univ i)
  have e2 := add_sum_erase (univ.erase i) t (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  rw [sum_neg_distrib]
  linarith

theorem sum_grid_le {g : ℝ → ℝ≥0∞} {u s : ℝ} (hg : MonotoneOn g (Set.Iio u)) (hs : 0 < s) :
    ∑' i : ℕ, g (u - (i + 1) * s) ≤ ENNReal.ofReal (1 / s) * ∫⁻ z in Set.Iio u, g z := by
  set I : ℕ → Set ℝ := fun i => Set.Ico (u - (i + 1) * s) (u - i * s) with hI
  have hsub : ∀ i, I i ⊆ Set.Iio u := by
    intro i x hx
    have : 0 ≤ (i : ℝ) * s := by positivity
    exact lt_of_lt_of_le hx.2 (by linarith)
  have h1 : ∀ i : ℕ, g (u - (i + 1) * s) ≤ ENNReal.ofReal (1 / s) * ∫⁻ z in I i, g z := by
    intro i
    have h2 : g (u - (i + 1) * s) * ENNReal.ofReal s ≤ ∫⁻ z in I i, g z := by
      have hv : volume (I i) = ENNReal.ofReal s := by
        rw [hI, Real.volume_Ico]; congr 1; ring
      rw [← hv, ← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Ico fun x hx => ?_
      refine hg ?_ (hsub i hx) hx.1
      exact hsub i ⟨le_rfl, lt_of_le_of_lt hx.1 hx.2⟩
    calc g (u - (i + 1) * s)
        = ENNReal.ofReal (1 / s) * (g (u - (i + 1) * s) * ENNReal.ofReal s) := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hs.ne',
            ENNReal.ofReal_one, mul_one]
      _ ≤ _ := by gcongr
  refine (tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  gcongr
  rw [← lintegral_iUnion (fun i => measurableSet_Ico)]
  · exact lintegral_mono_set (Set.iUnion_subset hsub)
  · refine (pairwise_disjoint_on _).2 fun i j hij => ?_
    refine Set.disjoint_left.2 fun x h1 h2 => ?_
    have h3 : ((i : ℝ) + 1) * s ≤ j * s := by
      have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast hij
      gcongr
    linarith [h1.1, h2.2]

theorem tsum_mul_exp_le {x : ℝ} (hx : 0 < x) :
    ∑' d : ℕ, ENNReal.ofReal (d * Real.exp (-(d * x))) ≤ ENNReal.ofReal (1 / x ^ 2) := by
  set r := Real.exp (-x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have e : ∀ d : ℕ, (d : ℝ) * Real.exp (-(d * x)) = d * r ^ d := by
    intro d
    rw [hr, ← Real.exp_natCast_mul]; congr 2; ring
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity)
    (hasSum_coe_mul_geometric_of_norm_lt_one hn).summable, tsum_coe_mul_geometric_of_norm_lt_one hn]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Real.self_le_sinh_iff.2 (by positivity : 0 ≤ x / 2)
  rw [Real.sinh_eq] at h1
  set p := Real.exp (x / 2) with hp
  set q := Real.exp (-(x / 2)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hpq : p * q = 1 := by rw [hp, hq, ← Real.exp_add]; simp
  have hqq : q * q = r := by rw [hq, hr, ← Real.exp_add]; congr 1; ring
  have h2 : x * q ≤ 1 - r := by
    have := mul_le_mul_of_nonneg_right (by linarith : x ≤ p - q) hq0.le
    linarith [sub_mul p q q]
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  have h3 := mul_self_le_mul_self (by positivity) h2
  nlinarith

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma T_int (a b : ℝ) : IntervalIntegrable (T μ) volume a b := (T_antitone μ).intervalIntegrable

lemma T_sq_antitone : Antitone fun w => T μ w ^ 2 := fun _ _ h =>
  pow_le_pow_left₀ (T_nonneg μ _) (T_antitone μ h) 2

lemma T_sq_int (a b : ℝ) : IntervalIntegrable (fun w => T μ w ^ 2) volume a b :=
  (T_sq_antitone μ).intervalIntegrable

lemma U_antitone (b : ℝ) : Antitone (U μ b) := by
  intro z z' h
  have := intervalIntegral.integral_add_adjacent_intervals (T_int μ z z') (T_int μ z' b)
  have h0 := intervalIntegral.integral_nonneg_of_forall (μ := volume) h fun w => T_nonneg μ w
  unfold U
  linarith

lemma V_antitone (b : ℝ) : Antitone (V μ b) := by
  intro z z' h
  have := intervalIntegral.integral_add_adjacent_intervals (T_sq_int μ z z') (T_sq_int μ z' b)
  have h0 := intervalIntegral.integral_nonneg_of_forall (μ := volume) h
    fun w => sq_nonneg (T μ w)
  unfold V
  linarith

lemma U_pos (hT : ∀ w, 0 < T μ w) {z b : ℝ} (h : z < b) : 0 < U μ b z :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (T_int μ z b) (fun w _ => hT w) h

lemma V_pos (hT : ∀ w, 0 < T μ w) {z b : ℝ} (h : z < b) : 0 < V μ b z :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (T_sq_int μ z b) (fun w _ => pow_pos (hT w) 2) h

omit [IsProbabilityMeasure μ] in
lemma V_nonneg {z b : ℝ} (h : z ≤ b) : 0 ≤ V μ b z :=
  intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _

lemma continuous_V (b : ℝ) : Continuous (V μ b) := by
  have h := (intervalIntegral.continuous_primitive (T_sq_int μ) b).neg
  refine h.congr fun z => ?_
  simp only [Pi.neg_apply]
  rw [V, intervalIntegral.integral_symm, neg_neg]

lemma measurable_U (b : ℝ) : Measurable (U μ b) := (U_antitone μ b).measurable

lemma T_right (x : ℝ) : ContinuousWithinAt (T μ) (Set.Ici x) x := by
  have e : T μ = fun w => 1 - ProbabilityTheory.cdf μ w := by
    funext w
    rw [ProbabilityTheory.cdf_eq_real, T, ← probReal_compl_eq_one_sub measurableSet_Iic,
      Set.compl_Iic]
  rw [e]
  exact continuousWithinAt_const.sub ((ProbabilityTheory.cdf μ).right_continuous x)

theorem sum_tail_ge {z s b : ℝ} (hs : 0 < s) (hb : b ≤ z + s * n) :
    U μ b z / s ≤ ∑ l : Fin (n + 1), T μ (z + s * (l : ℝ)) := by
  rw [div_le_iff₀ hs]
  have h1 : U μ b z ≤ ∫ w in z..z + s * n, T μ w := by
    have := intervalIntegral.integral_add_adjacent_intervals (T_int μ z b) (T_int μ b (z + s * n))
    have h0 := intervalIntegral.integral_nonneg_of_forall (μ := volume) hb fun w => T_nonneg μ w
    unfold U
    linarith
  have h2 : ∫ w in z..z + s * n, T μ w = s * ∫ x in (0 : ℝ)..n, T μ (z + s * x) := by
    rw [intervalIntegral.mul_integral_comp_add_mul, mul_zero, add_zero]
  have hanti : Antitone fun x => T μ (z + s * x) := fun x y h =>
    T_antitone μ (by gcongr)
  have h3 : ∫ x in (0 : ℝ)..n, T μ (z + s * x) ≤ ∑ l ∈ range n, T μ (z + s * (l : ℝ)) := by
    have := AntitoneOn.integral_le_sum (x₀ := 0) (a := n) (hanti.antitoneOn _)
    simpa only [zero_add] using this
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => T μ (z + s * (l : ℝ))) (n + 1), sum_range_succ]
  have h4 := T_nonneg μ (z + s * (n : ℝ))
  calc U μ b z ≤ s * ∫ x in (0 : ℝ)..n, T μ (z + s * x) := h1.trans h2.le
    _ ≤ s * (∑ l ∈ range n, T μ (z + s * (l : ℝ)) + T μ (z + s * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hs.le
    _ = _ := mul_comm _ _

/-- The mean of `(Y' - Y)⁺` on `z < Y`, `Y' ≤ a`. -/
theorem mean_diff_le {z a b : ℝ} (hab : a ≤ b) (hzb : z < b) :
    ∫⁻ p in {p : ℝ × ℝ | z < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ a}, ENNReal.ofReal (p.2 - p.1) ∂(μ.prod μ)
      ≤ ENNReal.ofReal (T μ z * U μ b z - V μ b z) := by
  set B : Set ((ℝ × ℝ) × ℝ) := {q | z < q.1.1 ∧ q.1.1 ≤ q.2 ∧ q.2 < q.1.2 ∧ q.2 < b} with hB
  have mB : MeasurableSet B := by
    have m1 : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.1 := measurable_fst.comp measurable_fst
    have m2 : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.2 := measurable_snd.comp measurable_fst
    have m3 : Measurable fun q : (ℝ × ℝ) × ℝ => q.2 := measurable_snd
    exact (measurableSet_lt measurable_const m1).inter ((measurableSet_le m1 m3).inter
      ((measurableSet_lt m3 m2).inter (measurableSet_lt m3 measurable_const)))
  have mS : MeasurableSet {p : ℝ × ℝ | z < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ a} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have h1 : ∫⁻ p in {p : ℝ × ℝ | z < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ a},
      ENNReal.ofReal (p.2 - p.1) ∂(μ.prod μ) ≤ ((μ.prod μ).prod volume) B := by
    rw [Measure.prod_apply mB]
    refine le_trans (setLIntegral_mono' mS fun p hp => ?_) (setLIntegral_le_lintegral _ _)
    rw [← Real.volume_Ico]
    refine measure_mono fun w hw => ?_
    exact ⟨hp.1, hw.1, hw.2, hw.2.trans_le (hp.2.2.trans hab)⟩
  refine h1.trans ?_
  rw [Measure.prod_apply_symm mB]
  have h2 : ∀ w : ℝ, (μ.prod μ) ((fun p => (p, w)) ⁻¹' B)
      ≤ (Set.Ioc z b).indicator (fun w => ENNReal.ofReal ((T μ z - T μ w) * T μ w)) w := by
    intro w
    by_cases hw : w ∈ Set.Ioc z b
    · rw [Set.indicator_of_mem hw]
      have hs : (fun p : ℝ × ℝ => (p, w)) ⁻¹' B ⊆ Set.Ioc z w ×ˢ Set.Ioi w := by
        intro p hp
        exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2.1⟩
      refine (measure_mono hs).trans ?_
      rw [Measure.prod_prod, ENNReal.ofReal_mul (sub_nonneg.2 (T_antitone μ hw.1.le)), ofReal_T]
      gcongr
      have e : Set.Ioc z w = Set.Ioi z \ Set.Ioi w := by
        ext x; simp
      rw [e, T, T, ← measureReal_sdiff (Set.Ioi_subset_Ioi hw.1.le) measurableSet_Ioi,
        ofReal_measureReal (measure_ne_top _ _)]
    · rw [Set.indicator_of_notMem hw]
      have : (fun p : ℝ × ℝ => (p, w)) ⁻¹' B = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp => hw ?_
        exact ⟨hp.1.trans_le hp.2.1, hp.2.2.2.le⟩
      rw [this, measure_empty]
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_indicator measurableSet_Ioc]
  have hint : IntervalIntegrable (fun w => (T μ z - T μ w) * T μ w) volume z b := by
    have := ((T_int μ z b).const_mul (T μ z)).sub (T_sq_int μ z b)
    refine this.congr fun w _ => ?_
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hzb.le).1 hint)]
  · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← intervalIntegral.integral_of_le hzb.le, U, V, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((T_int μ z b).const_mul _) (T_sq_int μ z b)]
    refine intervalIntegral.integral_congr fun w _ => ?_
    ring
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun w hw => ?_)
    exact mul_nonneg (sub_nonneg.2 (T_antitone μ hw.1.le)) (T_nonneg μ w)

theorem lintegral_log_bound {u a b : ℝ} (hua : u ≤ a) (hab : a < b) (hT : ∀ w, 0 < T μ w) :
    ∫⁻ z in Set.Ioc u a, ENNReal.ofReal ((T μ z * U μ b z - V μ b z) / U μ b z ^ 2)
      ≤ ENNReal.ofReal (Real.log (V μ b u / V μ b a) / 4) := by
  have hVp : ∀ z, z ≤ a → 0 < V μ b z := fun z hz => V_pos μ hT (hz.trans_lt hab)
  have h1 : ∀ z ∈ Set.Ioc u a, ENNReal.ofReal ((T μ z * U μ b z - V μ b z) / U μ b z ^ 2)
      ≤ ENNReal.ofReal (T μ z ^ 2 * (1 / (4 * V μ b z))) := by
    intro z hz
    refine ENNReal.ofReal_le_ofReal ?_
    have hU := U_pos μ hT (hz.2.trans_lt hab)
    have hV := hVp z hz.2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (T μ z * U μ b z - 2 * V μ b z)]
  have hint : IntervalIntegrable (fun z => T μ z ^ 2 * (1 / (4 * V μ b z))) volume u a := by
    refine (T_sq_int μ u a).mul_continuousOn ?_
    refine continuousOn_const.div (continuousOn_const.mul (continuous_V μ b).continuousOn)
      fun z hz => ?_
    rw [Set.uIcc_of_le hua] at hz
    exact (mul_pos four_pos (hVp z hz.2)).ne'
  refine (setLIntegral_mono' measurableSet_Ioc h1).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hua).1 hint)]
  · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← intervalIntegral.integral_of_le hua]
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hua
      (f := fun z => -(Real.log (V μ b z) / 4)) ?_ ?_ hint]
    · rw [Real.log_div (hVp u hua).ne' (hVp a le_rfl).ne']; ring
    · have hne : ∀ z ∈ Set.Icc u a, V μ b z ≠ 0 := fun z hz => (hVp z hz.2).ne'
      exact (((continuous_V μ b).continuousOn.log hne).div_const 4).neg
    · intro z hz
      have hV := hVp z hz.2.le
      have d1 : HasDerivWithinAt (V μ b) (-(T μ z ^ 2)) (Set.Ici z) z :=
        intervalIntegral.integral_hasDerivWithinAt_left (T_sq_int μ z b) (t := Set.Ioi z)
          ((T_sq_antitone μ).measurable.stronglyMeasurable.stronglyMeasurableAtFilter)
          (((T_right μ z).pow 2).mono Set.Ioi_subset_Ici_self)
      have d2 := (((d1.mono Set.Ioi_subset_Ici_self).log hV.ne').div_const 4).neg
      convert d2 using 1
      field_simp
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun z hz => ?_)
    have := hVp z hz.2
    simp only [Pi.zero_apply]
    positivity

lemma lintegral_left_aux {θ W u c : ℝ} (hθ0 : 0 < θ) (hW0 : 0 < W) (hm : c ≤ u) :
    ∫⁻ z in Set.Ioc c u, ENNReal.ofReal (θ * W / (W + θ * (u - z)) ^ 2) ≤ 1 := by
  have hP : ∀ z, z ≤ u → 0 < W + θ * (u - z) := fun z hz => by
    have := mul_nonneg hθ0.le (sub_nonneg.2 hz)
    linarith
  have hc : ContinuousOn (fun z => θ * W / (W + θ * (u - z)) ^ 2) (Set.uIcc c u) := by
    rw [Set.uIcc_of_le hm]
    have hne : ∀ z ∈ Set.Icc c u, (W + θ * (u - z)) ^ 2 ≠ 0 := fun z hz =>
      (pow_pos (hP z hz.2) 2).ne'
    have hcd : Continuous fun z => (W + θ * (u - z)) ^ 2 := by fun_prop
    have hcn : Continuous fun _ : ℝ => θ * W := continuous_const
    have hq := hcn.continuousOn.mul (hcd.continuousOn.inv₀ hne)
    refine hq.congr fun z _ => ?_
    exact div_eq_mul_inv _ _
  have hint := hc.intervalIntegrable (μ := volume)
  have hd : ∀ z ∈ Set.uIcc c u,
      HasDerivAt (fun z => W / (W + θ * (u - z))) (θ * W / (W + θ * (u - z)) ^ 2) z := by
    intro z hz
    rw [Set.uIcc_of_le hm] at hz
    have hp := hP z hz.2
    have d : HasDerivAt (fun z => W + θ * (u - z)) (-θ) z := by
      simpa using (((hasDerivAt_id z).const_sub u).const_mul θ).const_add W
    have d2 := (hasDerivAt_const z W).div d hp.ne'
    convert d2 using 1
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm).1 hint)]
  · rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← intervalIntegral.integral_of_le hm, hI]
    have := hP c hm
    have h3 : 0 ≤ W / (W + θ * (u - c)) := by positivity
    have h4 : W / (W + θ * (u - u)) = 1 := by rw [sub_self, mul_zero, add_zero, div_self hW0.ne']
    rw [h4]
    linarith
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun z hz => ?_)
    have := hP z hz.2
    simp only [Pi.zero_apply]
    positivity

theorem lintegral_left {u b : ℝ} (hub : u < b) (hT : ∀ w, 0 < T μ w) :
    ∫⁻ z in Set.Iic u, ENNReal.ofReal (T μ u * U μ b u / U μ b z ^ 2) ≤ 1 := by
  set θ := T μ u with hθ
  set W := U μ b u with hW
  have hθ0 : 0 < θ := hT u
  have hW0 : 0 < W := U_pos μ hT hub
  have hUz : ∀ z, z ≤ u → W + θ * (u - z) ≤ U μ b z := by
    intro z hz
    have e := intervalIntegral.integral_add_adjacent_intervals (T_int μ z u) (T_int μ u b)
    have h0 : ∫ _ in z..u, θ ≤ ∫ w in z..u, T μ w :=
      intervalIntegral.integral_mono_on hz intervalIntegrable_const (T_int μ z u)
        fun w hw => T_antitone μ hw.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h0
    rw [hW]
    unfold U at *
    linarith
  have hP : ∀ z, z ≤ u → 0 < W + θ * (u - z) := fun z hz => by
    have := mul_nonneg hθ0.le (sub_nonneg.2 hz)
    linarith
  have hfin : ∀ m : ℕ, ∫⁻ z in Set.Ioc (u - m) u, ENNReal.ofReal (θ * W / U μ b z ^ 2) ≤ 1 := by
    intro m
    have hm : u - m ≤ u := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h1 : ∀ z ∈ Set.Ioc (u - m) u, ENNReal.ofReal (θ * W / U μ b z ^ 2)
        ≤ ENNReal.ofReal (θ * W / (W + θ * (u - z)) ^ 2) := by
      intro z hz
      refine ENNReal.ofReal_le_ofReal ?_
      have := hP z hz.2
      have := hUz z hz.2
      gcongr
    refine (setLIntegral_mono' measurableSet_Ioc h1).trans ?_
    exact lintegral_left_aux hθ0 hW0 hm
  have hcov : AECover (volume.restrict (Set.Iic u)) atTop fun m : ℕ => Set.Ioi (u - m) := by
    refine aecover_Ioi ?_
    exact tendsto_atBot_add_const_left _ u (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      |>.congr fun m => by simp [sub_eq_add_neg]
  have hlim := hcov.lintegral_tendsto_of_nat (f := fun z => ENNReal.ofReal (θ * W / U μ b z ^ 2))
    ((measurable_const.div ((measurable_U μ b).pow_const 2)).ennreal_ofReal.aemeasurable)
  refine le_of_tendsto' hlim fun m => ?_
  rw [Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Iic]
  exact hfin m

end Shepp.Hull
