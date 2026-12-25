import Shepp.Measurability

/-!
# Sums over the zeros

`lintegral_branches_le`: the inequality of the area formula on the line for a function with several
branches. `zeroMeasure a` is the counting measure on the real zeros of the polynomial with
coefficients `a`; it depends measurably on `a`, so sums over the zeros can be integrated.
-/

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace Shepp

/-- The points of `D` at the height `t` that are not critical. -/
def branch (D : Set ℝ) (ψ ψ' : ℝ → ℝ) (t : ℝ) : Set ℝ := {x | x ∈ D ∧ ψ x = t ∧ ψ' x ≠ 0}

theorem lintegral_branches_le {ψ ψ' : ℝ → ℝ} {D : Set ℝ} (hD : MeasurableSet D)
    (hψ : ∀ x ∈ D, HasDerivAt ψ (ψ' x) x) (hψ' : Measurable ψ') {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ t : ℝ, ∫⁻ x in branch D ψ ψ' t, w x / ENNReal.ofReal |ψ' x| ∂Measure.count
      ≤ ∫⁻ x in D, w x := by
  classical
  set D0 : Set ℝ := D ∩ {x | ψ' x ≠ 0} with hD0
  have mD0 : MeasurableSet D0 := hD.inter (hψ' (measurableSet_singleton 0).compl)
  set g : ℝ → ℝ≥0∞ := fun x => w x / ENNReal.ofReal |ψ' x| with hg
  have mg : Measurable g := hw.div (continuous_abs.measurable.comp hψ').ennreal_ofReal
  have hF : ∀ x ∈ D0, HasFDerivWithinAt ψ (fderiv ℝ ψ x) D0 x := fun x hx =>
    (hψ x hx.1).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨t, A, hdisj, mt, hcov, happ, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt ψ D0 (fderiv ℝ ψ) hF
      (fun A => if A 1 = 0 then 1 else ‖A 1‖₊ / 2) (fun A => by
        split_ifs with h
        · exact one_ne_zero
        · exact div_ne_zero (nnNorm_ne_zero_iff.2 h) two_ne_zero)
  set E : ℕ → Set ℝ := fun k => D0 ∩ t k with hE
  have mE : ∀ k, MeasurableSet (E k) := fun k => mD0.inter (mt k)
  have dE : Pairwise (Function.onFun Disjoint E) := fun k k' h =>
    (hdisj h).mono Set.inter_subset_right Set.inter_subset_right
  have cE : D0 = ⋃ k, E k := by
    rw [hE, ← Set.inter_iUnion, Set.inter_eq_left.2 hcov]
  have inj : ∀ k, Set.InjOn ψ (E k) := by
    intro k x hx y hy hxy
    obtain ⟨z, hz, hAz⟩ := hA ⟨x, hx.1⟩ k
    have h1 : A k 1 = ψ' z := by
      rw [hAz, fderiv_apply_one_eq_deriv]; exact (hψ z hz.1).deriv
    have h0 : A k 1 ≠ 0 := by rw [h1]; exact hz.2
    have h2 := happ k x hx y hy
    simp only [h0, ite_false] at h2
    rw [hxy, sub_self, zero_sub, norm_neg] at h2
    have h3 : A k (x - y) = (x - y) * A k 1 := by
      conv_lhs => rw [← mul_one (x - y), ← smul_eq_mul, map_smul, smul_eq_mul]
    rw [h3, norm_mul] at h2
    have h4 : (0 : ℝ) < ‖A k 1‖ := norm_pos_iff.2 h0
    have h5 : ((‖A k 1‖₊ / 2 : ℝ≥0) : ℝ) = ‖A k 1‖ / 2 := by simp
    rw [h5] at h2
    by_contra hne
    have h6 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith [mul_pos h6 h4]
  have hc : ∀ k, ContinuousOn ψ (E k) := fun k x hx =>
    (hψ x hx.1.1).continuousAt.continuousWithinAt
  -- the sum over one piece
  set h : ℕ → ℝ → ℝ≥0∞ := fun k s => ∫⁻ x in E k ∩ {x | ψ x = s}, g x ∂Measure.count with hh
  have sub : ∀ k s, (E k ∩ {x | ψ x = s}).Subsingleton := fun k s x hx y hy =>
    inj k hx.1 hy.1 (hx.2.trans hy.2.symm)
  have h_im : ∀ k, ∀ x ∈ E k, h k (ψ x) = g x := by
    intro k x hx
    have e : E k ∩ {y | ψ y = ψ x} = {x} :=
      (sub k (ψ x)).eq_singleton_of_mem ⟨hx, rfl⟩
    simp only [hh]
    rw [e, lintegral_singleton, Measure.count_singleton, mul_one]
  have h_out : ∀ k s, s ∉ ψ '' E k → h k s = 0 := by
    intro k s hs
    have e : E k ∩ {y | ψ y = s} = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hy => hs ⟨y, hy.1, hy.2⟩
    simp only [hh]
    rw [e, Measure.restrict_empty, lintegral_zero_measure]
  have mim : ∀ k, MeasurableSet (ψ '' E k) := fun k =>
    (mE k).image_of_continuousOn_injOn (hc k) (inj k)
  have mh : ∀ k, Measurable (h k) := by
    intro k
    have me := (hc k).measurableEmbedding (mE k) (inj k)
    have e : h k = Function.extend ((E k).domRestrict ψ) (fun x => g x) 0 := by
      funext s
      by_cases hs : s ∈ ψ '' E k
      · obtain ⟨x, hx, rfl⟩ := hs
        rw [h_im k x hx]
        exact (me.injective.extend_apply (fun x => g x) 0 (⟨x, hx⟩ : E k)).symm
      · rw [h_out k s hs, Function.extend_apply' _ _ _ fun hx => hs (by
          obtain ⟨x, hx⟩ := hx
          exact ⟨x.1, x.2, hx⟩)]
        rfl
    rw [e]
    exact me.measurable_extend (mg.comp measurable_subtypeVal) measurable_zero
  have hint : ∀ k, ∫⁻ s, h k s = ∫⁻ x in E k, w x := by
    intro k
    have e1 : ∫⁻ s, h k s = ∫⁻ s in ψ '' E k, h k s := by
      rw [← lintegral_indicator (mim k)]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ ψ '' E k
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs, h_out k s hs]
    rw [e1, lintegral_image_eq_lintegral_abs_deriv_mul (mE k)
      (fun x hx => (hψ x hx.1.1).hasDerivWithinAt) (inj k)]
    refine setLIntegral_congr_fun (mE k) fun x hx => ?_
    rw [h_im k x hx]
    have hx0 : ENNReal.ofReal |ψ' x| ≠ 0 := (ENNReal.ofReal_pos.2 (abs_pos.2 hx.1.2)).ne'
    exact ENNReal.mul_div_cancel hx0 ENNReal.ofReal_ne_top
  have hsplit : ∀ s, ∫⁻ x in branch D ψ ψ' s, g x ∂Measure.count = ∑' k, h k s := by
    intro s
    have e : branch D ψ ψ' s = ⋃ k, E k ∩ {x | ψ x = s} := by
      rw [← Set.iUnion_inter, ← cE]
      ext x
      simp only [branch, hD0, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [e, lintegral_iUnion (fun k => (sub k s).measurableSet) fun k k' hk =>
      (dE hk).mono Set.inter_subset_left Set.inter_subset_left]
  calc ∫⁻ s, ∫⁻ x in branch D ψ ψ' s, g x ∂Measure.count = ∫⁻ s, ∑' k, h k s :=
        lintegral_congr hsplit
    _ = ∑' k, ∫⁻ s, h k s := lintegral_tsum fun k => (mh k).aemeasurable
    _ = ∑' k, ∫⁻ x in E k, w x := tsum_congr hint
    _ = ∫⁻ x in D0, w x := by rw [cE, lintegral_iUnion mE dE]
    _ ≤ ∫⁻ x in D, w x := lintegral_mono_set Set.inter_subset_left

/-! ### The zeros as a measurable family of measures -/

variable {n : ℕ}

open Classical in
/-- The counting measure on the real zeros. -/
noncomputable def zeroMeasure (a : Fin (n + 1) → ℝ) : Measure ℝ :=
  if a = 0 then 0 else Measure.count.restrict (realZeros a)

lemma zeroMeasure_of_ne {a : Fin (n + 1) → ℝ} (ha : a ≠ 0) :
    zeroMeasure a = Measure.count.restrict (realZeros a) := ite_eq_right ha

lemma zeroMeasure_apply {a : Fin (n + 1) → ℝ} (ha : a ≠ 0) {S : Set ℝ} (hS : MeasurableSet S) :
    zeroMeasure a S = ((realZeros a ∩ S).ncard : ℝ≥0∞) := by
  have hfin := (finite_realZeros_and_ncard_le ha).1.subset (Set.inter_subset_left (t := S))
  rw [zeroMeasure_of_ne ha, Measure.restrict_apply hS, Set.inter_comm,
    Measure.count_apply hfin.measurableSet, ← hfin.cast_ncard_eq]
  rfl

lemma zeroMeasure_univ_le (a : Fin (n + 1) → ℝ) : zeroMeasure a Set.univ ≤ n := by
  by_cases ha : a = 0
  · simp [zeroMeasure, ha]
  · rw [zeroMeasure_apply ha MeasurableSet.univ, Set.inter_univ]
    exact_mod_cast (finite_realZeros_and_ncard_le ha).2

instance (a : Fin (n + 1) → ℝ) : IsFiniteMeasure (zeroMeasure a) :=
  ⟨(zeroMeasure_univ_le a).trans_lt (ENNReal.natCast_lt_top n)⟩

lemma measurable_zeroMeasure_apply {S : Set ℝ} (hS : MeasurableSet S)
    (hc : ∀ p r : ℚ, MeasurableSet {a : Fin (n + 1) → ℝ | ∃ x ∈ Set.Icc (p : ℝ) r, x ∈ realZeros a ∩ S}) :
    Measurable fun a : Fin (n + 1) → ℝ => zeroMeasure a S := by
  classical
  set N : (Fin (n + 1) → ℝ) → ℕ := fun a => if a = 0 then 0 else (realZeros a ∩ S).ncard with hN
  have e : (fun a : Fin (n + 1) → ℝ => zeroMeasure a S) = fun a => ((N a : ℕ) : ℝ≥0∞) := by
    funext a
    by_cases ha : a = 0
    · simp [zeroMeasure, hN, ha]
    · rw [zeroMeasure_apply ha hS]; simp [hN, ha]
  rw [e]
  refine (measurable_from_top (f := fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_of_Ici fun m => ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hset : N ⁻¹' Set.Ici m =
      {0}ᶜ ∩ ⋃ (p : Fin m → ℚ) (r : Fin m → ℚ) (_ : Pairwise fun i j =>
        Disjoint (Set.Icc (p i : ℝ) (r i)) (Set.Icc (p j : ℝ) (r j))),
        ⋂ i, {a | ∃ x ∈ Set.Icc (p i : ℝ) (r i), x ∈ realZeros a ∩ S} := by
    ext a
    by_cases ha : a = 0
    · subst ha
      simp [hN, hm.ne']
    · have h := le_ncard_iff_exists_rat_Icc
        ((finite_realZeros_and_ncard_le ha).1.subset (Set.inter_subset_left (t := S))) m
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff, ha, not_false_eq_true, true_and, Set.mem_iUnion, Set.mem_iInter,
        Set.mem_ofPred_eq, exists_prop, hN, ite_false] at h ⊢
      exact h
  rw [hset]
  exact (measurableSet_singleton _).compl.inter <|
    .iUnion fun p => .iUnion fun r => .iUnion fun _ => .iInter fun i => hc _ _

theorem measurable_zeroMeasure : Measurable (zeroMeasure (n := n)) := by
  refine Measurable.measure_of_isPiSystem (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_
  · rintro _ ⟨c, rfl⟩
    refine measurable_zeroMeasure_apply measurableSet_Iic fun p r => ?_
    convert (isClosed_exists_zero_mem_Icc (n := n) (p : ℝ) (min (r : ℝ) c)).measurableSet using 1
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_inter_iff, Set.mem_Iic, le_min_iff]
    constructor
    · rintro ⟨x, h1, h2, h3⟩
      exact ⟨x, ⟨h1.1, h1.2, h3⟩, h2⟩
    · rintro ⟨x, h1, h2⟩
      exact ⟨x, ⟨h1.1, h1.2.1⟩, h2, h1.2.2⟩
  · refine measurable_zeroMeasure_apply MeasurableSet.univ fun p r => ?_
    simp only [Set.inter_univ]
    exact (isClosed_exists_zero_mem_Icc _ _).measurableSet

/-- The zeros as a kernel. -/
noncomputable def zeroKernel (n : ℕ) : Kernel (Fin (n + 1) → ℝ) ℝ :=
  ⟨zeroMeasure, measurable_zeroMeasure⟩

instance : IsFiniteKernel (zeroKernel n) :=
  ⟨⟨n, ENNReal.natCast_lt_top n, zeroMeasure_univ_le⟩⟩

/-- Sums over the zeros are measurable functions of the coefficients. -/
theorem measurable_lintegral_zeroMeasure {G : (Fin (n + 1) → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun a => ∫⁻ x, G (a, x) ∂(zeroMeasure a) :=
  hG.lintegral_kernel_prod_right' (κ := zeroKernel n)

end Shepp
