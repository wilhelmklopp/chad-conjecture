import Shepp.Small.Main
import Shepp.Gauss.Bounds
import Shepp.Gauss.Cells

/-!
# Gaussian coefficients: the exact bound in every degree

For independent centred Gaussian coefficients `E N_n ≤ 2 (1/2 + 1/3 + … + 1/(n+1))`, for every `n`.

The zeros in `(0, 1)` are counted by sign changes on fine grids (`Cells.lean`), and the probability of a
sign change between two neighbouring points of the grid is at most `s / π` (`Pair.lean`), with
`s = sinh (U / M)` on the grid `tanh (U i / M)` and `s = √2 sinh (n T / (2 M))` on the grid
`exp (-T (1 - i / M))` (`Bounds.lean`). For `T = 1 / n` and `tanh U ≥ exp (-T)` Fatou's lemma gives
`E N_n ≤ (4 / π) (U + 1 / √2)`, which is enough for `n ≥ 5`. The Kac–Rice formula is not used.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal

namespace Shepp.Gauss

variable {n : ℕ}

open Classical in
/-- The number of cells of the grid `g (i / M)` with a sign change. -/
noncomputable def cells (g : ℝ → ℝ) (M : ℕ) (a : Fin (n + 1) → ℝ) : ℕ :=
  #((range M).filter fun i : ℕ =>
    lin (pw n (g ((i : ℝ) / M))) a * lin (pw n (g (((i + 1 : ℕ) : ℝ) / M))) a < 0)

theorem cells_eq (g : ℝ → ℝ) (M : ℕ) (a : Fin (n + 1) → ℝ) : (cells g M a : ℝ≥0∞) =
    ∑ i ∈ range M, Set.indicator {a | lin (pw n (g ((i : ℝ) / M))) a
      * lin (pw n (g (((i + 1 : ℕ) : ℝ) / M))) a < 0} (fun _ => (1 : ℝ≥0∞)) a := by
  classical
  unfold cells
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Set.indicator_apply]
  by_cases h : lin (pw n (g ((i : ℝ) / M))) a * lin (pw n (g (((i + 1 : ℕ) : ℝ) / M))) a < 0
  · rw [ite_eq_left h, ite_eq_left (by exact h), Nat.cast_one]
  · rw [ite_eq_right h, ite_eq_right (by exact h), Nat.cast_zero]

theorem measurableSet_opposite (p q : Fin (n + 1) → ℝ) : MeasurableSet {a | lin p a * lin q a < 0} :=
  measurableSet_lt (by unfold lin; fun_prop) measurable_const

theorem measurable_cells (g : ℝ → ℝ) (M : ℕ) :
    Measurable fun a : Fin (n + 1) → ℝ => (cells g M a : ℝ≥0∞) := by
  simp only [cells_eq]
  exact Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.indicator (measurableSet_opposite _ _)

theorem lintegral_cells_le {v : ℝ≥0} {g : ℝ → ℝ} {M : ℕ} {s : ℝ}
    (h : ∀ i ∈ range M, nu (n + 1) v {a | lin (pw n (g ((i : ℝ) / M))) a
      * lin (pw n (g (((i + 1 : ℕ) : ℝ) / M))) a < 0} ≤ ENNReal.ofReal (s / Real.pi)) :
    ∫⁻ a, (cells g M a : ℝ≥0∞) ∂(nu (n + 1) v) ≤ ENNReal.ofReal (M * s / Real.pi) := by
  simp only [cells_eq]
  rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (measurableSet_opposite _ _)]
  refine (sum_le_sum fun i hi => ?_).trans (b := ∑ i ∈ range M, ENNReal.ofReal (s / Real.pi)) ?_
  · rw [lintegral_indicator_const (measurableSet_opposite _ _), one_mul]
    exact h i hi
  · rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc,
      ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]

/-! ### The two grids -/

/-- The grid away from `1`. -/
noncomputable def g1 (U u : ℝ) : ℝ := Real.tanh (U * u)

/-- The grid near `1`. -/
noncomputable def g2 (T u : ℝ) : ℝ := Real.exp (-(T * (1 - u)))

theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.tanh = Real.sinh / Real.cosh := by
    funext y
    rw [Real.tanh_eq_sinh_div_cosh, Pi.div_apply]
  rw [e]
  refine h.congr_deriv ?_
  congr 1
  have := Real.cosh_sq x
  linarith [this]

theorem tanh_strictMono : StrictMono Real.tanh :=
  strictMono_of_hasDerivAt_pos hasDerivAt_tanh fun x => by
    have := Real.cosh_pos x
    positivity

theorem continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh x).continuousAt

theorem lintegral_g1 {v : ℝ≥0} (hv : v ≠ 0) {U : ℝ} (hU : 0 ≤ U) (M : ℕ) :
    ∫⁻ a, (cells (n := n) (g1 U) M a : ℝ≥0∞) ∂(nu (n + 1) v)
      ≤ ENNReal.ofReal (M * Real.sinh (U / M) / Real.pi) := by
  refine lintegral_cells_le fun i hi => ?_
  have hd : U * (((i + 1 : ℕ) : ℝ) / M) - U * ((i : ℝ) / M) = U / M := by push_cast; ring
  refine measure_opposite_le hv _ _ (Real.sinh_nonneg_iff.2 (by positivity)) (dot_pw_pos ?_ ?_) ?_
  · exact tanh_nonneg (by positivity)
  · exact tanh_nonneg (by positivity)
  · rw [← hd]
    exact dot_tanh _ _

theorem lintegral_g2 {v : ℝ≥0} (hv : v ≠ 0) {T : ℝ} (hT : 0 ≤ T) (M : ℕ) :
    ∫⁻ a, (cells (n := n) (g2 T) M a : ℝ≥0∞) ∂(nu (n + 1) v)
      ≤ ENNReal.ofReal (M * (√2 * Real.sinh (n * T / 2 / M)) / Real.pi) := by
  have hs : 0 ≤ √2 * Real.sinh (n * T / 2 / M) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sinh_nonneg_iff.2 (by positivity))
  refine lintegral_cells_le fun i hi => ?_
  refine measure_opposite_le hv _ _ hs (dot_pw_pos (Real.exp_pos _).le (Real.exp_pos _).le) ?_
  have h := dot_exp (n := n) (T * (1 - (i : ℝ) / M)) (T * (1 - ((i + 1 : ℕ) : ℝ) / M))
  have hd : (n : ℝ) * (T * (1 - (i : ℝ) / M) - T * (1 - ((i + 1 : ℕ) : ℝ) / M))
      = 2 * (n * T / 2 / M) := by push_cast; ring
  have hc : Real.cosh (2 * (n * T / 2 / M)) = 1 + (√2 * Real.sinh (n * T / 2 / M)) ^ 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [hd, hc] at h
  exact h

theorem tendsto_mul_sinh (c : ℝ) : Tendsto (fun M : ℕ => (M : ℝ) * Real.sinh (c / M)) atTop (𝓝 c) := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sinh (c * x)) c 0 := by
    have h := (Real.hasDerivAt_sinh (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
    simpa [Function.comp_def] using h
  have h2 := h1.tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h2.congr fun M => ?_
  simp [div_eq_mul_inv]

/-! ### Almost surely the grids catch all zeros in `(0, 1)` -/

theorem ae_eventually_cells {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → ℝ} (hg : StrictMono g)
    (hgc : Continuous g) : ∀ᵐ a ∂(nu (n + 1) v), ∀ᶠ M : ℕ in atTop,
      (realZeros a ∩ Set.Ioo (g 0) (g 1)).ncard ≤ cells g M a := by
  classical
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h1 : ∀ᵐ a ∂(nu (n + 1) v), ∀ M i : ℕ, lin (pw n (g ((i : ℝ) / M))) a ≠ 0 := by
    rw [ae_all_iff]; intro M
    rw [ae_all_iff]; intro i
    exact ae_eval_ne_zero (gaussianReal 0 v) _
  filter_upwards [h1, ae_simple (n := n) (gaussianReal 0 v),
    ae_eval_ne_zero (n := n) (gaussianReal 0 v) 0] with a h1 h2 h3
  have ha0 : a 0 ≠ 0 := by
    intro h
    apply h3
    rw [Fin.sum_univ_succ]
    simp [h]
  have hfin := (realZeros_finite a 0 ha0).subset
    (Set.inter_subset_left (s := realZeros a) (t := Set.Ioo (g 0) (g 1)))
  set S := realZeros a ∩ Set.Ioo (g 0) (g 1) with hS
  have hpre : (g ⁻¹' S).Finite := hfin.preimage hg.injective.injOn
  have hZS : ((hpre.toFinset : Finset ℝ) : Set ℝ) = g ⁻¹' S := hpre.coe_toFinset
  have himg : g '' (g ⁻¹' S) = S := by
    refine Set.image_preimage_eq_of_subset fun x hx => ?_
    obtain ⟨u, -, hu⟩ := intermediate_value_Ioo zero_le_one hgc.continuousOn hx.2
    exact ⟨u, hu⟩
  have hcard : S.ncard = #hpre.toFinset := by
    have h := Set.ncard_image_of_injective (g ⁻¹' S) hg.injective
    rw [himg] at h
    exact h.trans ((congrArg Set.ncard hZS).symm.trans (Set.ncard_coe_finset _))
  have hmem : ∀ z ∈ hpre.toFinset, g z ∈ S := fun z hz => hpre.mem_toFinset.1 hz
  have h4 := eventually_card_le (F := fun u => lin (pw n (g u)) a) hpre.toFinset
    (fun z hz => ⟨hg.lt_iff_lt.1 (hmem z hz).2.1, hg.lt_iff_lt.1 (hmem z hz).2.2⟩)
    (fun z hz => (hmem z hz).1) h1 (fun z hz =>
      sign_change (f := fun x => ∑ l : Fin (n + 1), a l * x ^ (l : ℕ)) hg hgc
        (hasDerivAt_sum a (g z)) (h2 _ (hmem z hz).1) (hmem z hz).1)
  filter_upwards [h4] with M hM
  rw [hcard]
  refine hM.trans (le_of_eq ?_)
  unfold cells
  congr!

theorem g1_strictMono {U : ℝ} (hU : 0 < U) : StrictMono (g1 U) := fun _ _ h =>
  tanh_strictMono (mul_lt_mul_of_pos_left h hU)

theorem g2_strictMono {T : ℝ} (hT : 0 < T) : StrictMono (g2 T) := fun u w h => by
  refine Real.exp_lt_exp.2 ?_
  nlinarith

/-- Both grids together. -/
noncomputable def both (U T : ℝ) (M : ℕ) (a : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  (cells (g1 U) M a : ℝ≥0∞) + (cells (g2 T) M a : ℝ≥0∞)

theorem measurable_both (U T : ℝ) (M : ℕ) : Measurable (both (n := n) U T M) :=
  (measurable_cells _ _).add (measurable_cells _ _)

theorem ae_eventually_both {v : ℝ≥0} (hv : v ≠ 0) {U T : ℝ} (hU : 0 < U) (hT : 0 < T)
    (hUT : Real.exp (-T) < Real.tanh U) : ∀ᵐ a ∂(nu (n + 1) v), ∀ᶠ M : ℕ in atTop,
      ((realZeros a ∩ Set.Ioo 0 1).ncard : ℝ≥0∞) ≤ both U T M a := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have c1 : Continuous (g1 U) := continuous_tanh.comp (by fun_prop)
  have c2 : Continuous (g2 T) := by unfold g2; fun_prop
  filter_upwards [ae_eventually_cells (n := n) hv (g1_strictMono hU) c1,
    ae_eventually_cells (n := n) hv (g2_strictMono hT) c2,
    ae_eval_ne_zero (n := n) (gaussianReal 0 v) 0] with a h1 h2 h3
  have ha0 : a 0 ≠ 0 := by
    intro h
    apply h3
    rw [Fin.sum_univ_succ]
    simp [h]
  filter_upwards [h1, h2] with M h1 h2
  have e1 : g1 U 0 = 0 := by simp [g1]
  have e2 : g1 U 1 = Real.tanh U := by simp [g1]
  have e3 : g2 T 0 = Real.exp (-T) := by simp [g2]
  have e4 : g2 T 1 = 1 := by simp [g2]
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  have hsub : realZeros a ∩ Set.Ioo 0 1 ⊆ (realZeros a ∩ Set.Ioo 0 (Real.tanh U))
      ∪ (realZeros a ∩ Set.Ioo (Real.exp (-T)) 1) := by
    rintro x ⟨hx, h0, h1⟩
    rcases lt_or_ge x (Real.tanh U) with h | h
    · exact Or.inl ⟨hx, h0, h⟩
    · exact Or.inr ⟨hx, hUT.trans_le h, h1⟩
  have h4 := Set.ncard_le_ncard hsub (((realZeros_finite a 0 ha0).subset Set.inter_subset_left).union
    ((realZeros_finite a 0 ha0).subset Set.inter_subset_left))
  have h5 := h4.trans (Set.ncard_union_le _ _)
  unfold both
  exact_mod_cast h5.trans (add_le_add h1 h2)

/-! ### All four intervals -/

theorem ncard_Ioi_le_rev {a : Fin (n + 1) → ℝ} (ha : a (Fin.last n) ≠ 0) :
    (realZeros a ∩ Set.Ioi 1).ncard ≤ (realZeros (fun l => a (Fin.rev l)) ∩ Set.Ioo 0 1).ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun x => x⁻¹) ?_ (fun x _ y _ h => inv_injective h)
    ((realZeros_finite _ 0 (by simpa using ha)).subset Set.inter_subset_left)
  intro x hx
  have hx1 : (1 : ℝ) < x := hx.2
  have hx0 : 0 < x := one_pos.trans hx1
  exact ⟨inv_mem_realZeros_rev a x hx0.ne' hx.1, inv_pos.mpr hx0, inv_lt_one_of_one_lt₀ hx1⟩

open Reduction in
theorem ncard_le_four {a : Fin (n + 1) → ℝ} (ha : NoRel a) :
    (realZeros a).ncard ≤ (realZeros a ∩ Set.Ioo 0 1).ncard
      + (realZeros (fun l => a (Fin.rev l)) ∩ Set.Ioo 0 1).ncard
      + (realZeros (alt a) ∩ Set.Ioo 0 1).ncard
      + (realZeros (fun l => alt a (Fin.rev l)) ∩ Set.Ioo 0 1).ncard := by
  have hfin := realZeros_finite a 0 (ha.ne_zero 0)
  have h2 := ncard_Ioi_le_rev (ha.ne_zero (Fin.last n))
  have h4 := ncard_Ioi_le_rev (ha.alt.ne_zero (Fin.last n))
  have h3 := ncard_realZeros_alt a (Set.Ioo 0 1)
  rw [ncard_realZeros_alt] at h4
  have hcover : realZeros a ⊆ (realZeros a ∩ Set.Ioo 0 1) ∪ (realZeros a ∩ Set.Ioi 1)
      ∪ (realZeros a ∩ {x | -x ∈ Set.Ioo (0 : ℝ) 1}) ∪ (realZeros a ∩ {x | -x ∈ Set.Ioi (1 : ℝ)}) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply ha.ne_zero 0
      have h : ∑ l : Fin (n + 1), a l * (0 : ℝ) ^ (l : ℕ) = 0 := hx
      rw [Fin.sum_univ_succ] at h
      simpa using h
    have hx1 : x ≠ 1 := by
      rintro rfl
      exact one_notMem ha hx
    have hx2 : -x ≠ 1 := by
      intro h
      apply one_notMem ha.alt
      rw [mem_realZeros_alt, ← h, neg_neg]
      exact hx
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, Set.mem_ofPred_eq, hx,
      true_and]
    rcases lt_or_gt_of_ne hx0 with h | h
    · rcases lt_or_gt_of_ne hx2 with h' | h'
      · exact Or.inl (Or.inr ⟨by linarith, h'⟩)
      · exact Or.inr h'
    · rcases lt_or_gt_of_ne hx1 with h' | h'
      · exact Or.inl (Or.inl (Or.inl ⟨h, h'⟩))
      · exact Or.inl (Or.inl (Or.inr h'))
  have h5 := Set.ncard_le_ncard hcover (hfin.subset (by
    intro x hx
    rcases hx with ((hx | hx) | hx) | hx <;> exact hx.1))
  have u1 := Set.ncard_union_le ((realZeros a ∩ Set.Ioo 0 1) ∪ (realZeros a ∩ Set.Ioi 1)
    ∪ (realZeros a ∩ {x | -x ∈ Set.Ioo (0 : ℝ) 1})) (realZeros a ∩ {x | -x ∈ Set.Ioi (1 : ℝ)})
  have u2 := Set.ncard_union_le ((realZeros a ∩ Set.Ioo 0 1) ∪ (realZeros a ∩ Set.Ioi 1))
    (realZeros a ∩ {x | -x ∈ Set.Ioo (0 : ℝ) 1})
  have u3 := Set.ncard_union_le (realZeros a ∩ Set.Ioo 0 1) (realZeros a ∩ Set.Ioi 1)
  omega

/-- The bound with free parameters. -/
theorem lintegral_ncard_le {v : ℝ≥0} (hv : v ≠ 0) {U T : ℝ} (hU : 0 < U) (hT : 0 < T)
    (hUT : Real.exp (-T) < Real.tanh U) :
    ∫⁻ a, ((realZeros a).ncard : ℝ≥0∞) ∂(nu (n + 1) v)
      ≤ ENNReal.ofReal (4 / Real.pi * (U + n * T / √2)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have : (gaussianReal 0 v).IsNegInvariant := ⟨by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    exact h⟩
  have hA := Reduction.measurePreserving_alt (n := n) (gaussianReal 0 v)
  have hR := Reduction.measurePreserving_rev (n := n) (gaussianReal 0 v)
  have hRA := hR.comp hA
  have h0 := ae_eventually_both (n := n) hv hU hT hUT
  have ev : ∀ᵐ a ∂(nu (n + 1) v), ((realZeros a).ncard : ℝ≥0∞)
      ≤ liminf (fun M : ℕ => both U T M a + both U T M (fun l => a (Fin.rev l)) + both U T M (alt a)
        + both U T M (fun l => alt a (Fin.rev l))) atTop := by
    filter_upwards [Reduction.ae_noRel (n := n) (gaussianReal 0 v), h0,
      hR.quasiMeasurePreserving.ae h0, hA.quasiMeasurePreserving.ae h0,
      hRA.quasiMeasurePreserving.ae h0] with a ha h0 h1 h2 h3
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h0, h1, h2, h3] with M h0 h1 h2 h3
    refine (Nat.cast_le.2 (ncard_le_four ha)).trans ?_
    push_cast
    exact add_le_add (add_le_add (add_le_add h0 h1) h2) h3
  have mb := fun M => measurable_both (n := n) U T M
  have hbound : ∀ M : ℕ, ∫⁻ a, both U T M a ∂(nu (n + 1) v) ≤ ENNReal.ofReal
      ((M * Real.sinh (U / M) + M * (√2 * Real.sinh (n * T / 2 / M))) / Real.pi) := by
    intro M
    have p1 := Real.sinh_nonneg_iff.2 (by positivity : 0 ≤ U / M)
    have p2 := Real.sinh_nonneg_iff.2 (by positivity : 0 ≤ (n : ℝ) * T / 2 / M)
    unfold both
    rw [lintegral_add_left (measurable_cells _ _), add_div,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (lintegral_g1 hv hU.le M) (lintegral_g2 hv hT.le M)
  have hsum : ∀ M : ℕ, ∫⁻ a, (both U T M a + both U T M (fun l => a (Fin.rev l)) + both U T M (alt a)
        + both U T M (fun l => alt a (Fin.rev l))) ∂(nu (n + 1) v)
      ≤ ENNReal.ofReal
        (4 * ((M * Real.sinh (U / M) + M * (√2 * Real.sinh (n * T / 2 / M))) / Real.pi)) := by
    intro M
    have m1 : Measurable fun a : Fin (n + 1) → ℝ => both U T M (fun l => a (Fin.rev l)) :=
      (mb M).comp hR.measurable
    have m2 : Measurable fun a : Fin (n + 1) → ℝ => both U T M (alt a) := (mb M).comp hA.measurable
    have m3 : Measurable fun a : Fin (n + 1) → ℝ => both U T M a + both U T M (fun l => a (Fin.rev l)) :=
      (mb M).add m1
    have m4 : Measurable fun a : Fin (n + 1) → ℝ => both U T M a + both U T M (fun l => a (Fin.rev l))
        + both U T M (alt a) := m3.add m2
    rw [lintegral_add_left m4, lintegral_add_left m3, lintegral_add_left (mb M)]
    have e1 : ∫⁻ a, both U T M (fun l => a (Fin.rev l)) ∂(nu (n + 1) v)
        = ∫⁻ a, both U T M a ∂(nu (n + 1) v) := hR.lintegral_comp (mb M)
    have e2 : ∫⁻ a, both U T M (alt a) ∂(nu (n + 1) v)
        = ∫⁻ a, both U T M a ∂(nu (n + 1) v) := hA.lintegral_comp (mb M)
    have e3 : ∫⁻ a, both U T M (fun l => alt a (Fin.rev l)) ∂(nu (n + 1) v)
        = ∫⁻ a, both U T M a ∂(nu (n + 1) v) := hRA.lintegral_comp (mb M)
    rw [e1, e2, e3, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    calc _ = 4 * ∫⁻ a, both U T M a ∂(nu (n + 1) v) := by ring
      _ ≤ _ := by gcongr; exact hbound M
  have hlim : Tendsto (fun M : ℕ => ENNReal.ofReal
      (4 * ((M * Real.sinh (U / M) + M * (√2 * Real.sinh (n * T / 2 / M))) / Real.pi))) atTop
      (𝓝 (ENNReal.ofReal (4 / Real.pi * (U + n * T / √2)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 := tendsto_mul_sinh U
    have h2 := (tendsto_mul_sinh (n * T / 2)).const_mul (√2)
    have h3 := ((h1.add h2).div_const Real.pi).const_mul 4
    have h4 : 4 * ((U + √2 * (n * T / 2)) / Real.pi) = 4 / Real.pi * (U + n * T / √2) := by
      have h5 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
      have h6 : 0 < √(2 : ℝ) := by positivity
      have h7 : √2 * (n * T / 2) = n * T / √2 := by
        rw [eq_div_iff h6.ne']
        linear_combination (n * T / 2) * h5
      rw [h7]; ring
    rw [← h4]
    refine h3.congr fun M => ?_
    ring
  calc ∫⁻ a, ((realZeros a).ncard : ℝ≥0∞) ∂(nu (n + 1) v)
      ≤ ∫⁻ a, liminf (fun M : ℕ => both U T M a + both U T M (fun l => a (Fin.rev l))
          + both U T M (alt a) + both U T M (fun l => alt a (Fin.rev l))) atTop ∂(nu (n + 1) v) :=
        lintegral_mono_ae ev
    _ ≤ liminf (fun M : ℕ => ∫⁻ a, (both U T M a + both U T M (fun l => a (Fin.rev l))
          + both U T M (alt a) + both U T M (fun l => alt a (Fin.rev l))) ∂(nu (n + 1) v)) atTop := by
        refine lintegral_liminf_le fun M => ?_
        exact (((mb M).add ((mb M).comp hR.measurable)).add ((mb M).comp hA.measurable)).add
          ((mb M).comp hRA.measurable)
    _ ≤ liminf (fun M : ℕ => ENNReal.ofReal
        (4 * ((M * Real.sinh (U / M) + M * (√2 * Real.sinh (n * T / 2 / M))) / Real.pi))) atTop :=
        liminf_le_liminf (Eventually.of_forall hsum)
    _ = _ := hlim.liminf_eq

/-- `E N_n ≤ (4 / π) (log (1 + 2 n) / 2 + 1 / √2)` for all `n ≥ 1`. -/
theorem expectedZeros_gaussian_le_log {v : ℝ≥0} (hv : v ≠ 0) (hn : 1 ≤ n) :
    expectedZeros (gaussianReal 0 v) n
      ≤ 4 / Real.pi * (Real.log (1 + 2 * n) / 2 + 1 / √2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set U := Real.log (1 + 2 * n) / 2 with hU
  have hU0 : 0 < U := div_pos (Real.log_pos (by linarith)) two_pos
  have hexp : Real.exp (2 * U) = 1 + 2 * n := by
    rw [hU, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log (by positivity)]
  have hUT : Real.exp (-(1 / (n : ℝ))) < Real.tanh U := by
    have h1 : 1 / (n : ℝ) + 1 < Real.exp (1 / n) := Real.add_one_lt_exp (by positivity)
    have h2 : Real.tanh U = n / (n + 1) := by
      have h3 : Real.exp U * Real.exp U = 1 + 2 * n := by rw [← Real.exp_add, ← two_mul, hexp]
      have h4 := (Real.exp_pos U)
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
      have h5 := h4.ne'
      field_simp
      nlinarith [h3]
    rw [h2, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    calc ((n : ℝ) + 1) / n = 1 / n + 1 := by field_simp; ring
      _ < _ := h1
  have h := lintegral_ncard_le (n := n) hv hU0 (T := 1 / (n : ℝ)) (by positivity) hUT
  rw [mul_one_div_cancel hn'.ne'] at h
  unfold expectedZeros
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => Nat.cast_nonneg _)
    ((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp
      measurable_ncard_realZeros).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simpa only [ENNReal.ofReal_natCast] using h

/-- `H_K ≥ log K + 1/2`. -/
theorem log_add_half_le (K : ℕ) (hK : 1 ≤ K) :
    Real.log K + 1 / 2 ≤ ∑ s ∈ range K, 1 / ((s : ℝ) + 1) := by
  have h1 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' K
  have h2 := Real.one_half_lt_eulerMascheroniConstant
  rw [Real.eulerMascheroniSeq', ite_eq_right (by omega), harmonic] at h1
  push_cast at h1
  simp only [one_div] at h2 ⊢
  linarith

end Shepp.Gauss

namespace Shepp

open Gauss

/-- **Gaussian coefficients.** For independent centred Gaussian coefficients with a common positive
variance the expected number of distinct real zeros of a random polynomial of degree `n` is at most
`2 (1/2 + 1/3 + … + 1/(n+1))`, for every `n`. -/
theorem expectedZeros_gaussian_le {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) :
    expectedZeros (gaussianReal 0 v) n ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) := by
  have h0 := nullSingletonClass_gaussianReal (μ := 0) hv
  rcases Nat.lt_or_ge 4 n with hn | hn
  · have h1 := expectedZeros_gaussian_le_log (n := n) hv (by omega)
    have h2 := log_add_half_le (n + 1) (by omega)
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    set L := Real.log ((n : ℝ) + 1) with hL
    have h3 : Real.log (1 + 2 * n) ≤ Real.log 2 + L := by
      rw [hL, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have h4 : 2 * Real.log 2 + 2 / 5 ≤ L := by
      have h5 : Real.log 6 ≤ L := Real.log_le_log (by norm_num) (by linarith)
      have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h7 := Real.log_two_lt_d9
      have h8 := Real.log_three_gt_d9
      norm_num at h7 h8 ⊢
      linarith
    have h7 := Real.log_two_lt_d9
    have h8 := Real.log_two_gt_d9
    have h9 : 1 / √2 ≤ (442 / 625 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h10 : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      norm_num at h10 ⊢
      linarith
    have h10 : 4 / Real.pi ≤ (637 / 500 : ℝ) := by
      rw [div_le_iff₀ Real.pi_pos]
      have := Real.pi_gt_d2
      norm_num at this ⊢
      linarith
    have h11 : 4 / Real.pi * (Real.log (1 + 2 * n) / 2 + 1 / √2)
        ≤ 637 / 500 * ((Real.log 2 + L) / 2 + 442 / 625) := by
      refine mul_le_mul h10 (by linarith) ?_ (by norm_num)
      have : 0 ≤ Real.log (1 + 2 * n) := Real.log_nonneg (by linarith)
      positivity
    have h12 := h1.trans h11
    norm_num at h7 h8
    linarith only [h2, h4, h7, h8, h12]
  · refine expectedZeros_le_two_harmonic hn _ (fun x => measure_singleton x) ?_
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    exact h

end Shepp
