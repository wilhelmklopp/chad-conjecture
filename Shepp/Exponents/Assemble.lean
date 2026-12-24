import Shepp.Exponents.Path
import Shepp.Exponents.Roots
import Shepp.Exponents.Deletion
import Shepp.Exponents.Rows
import Shepp.Exponents.Analytic

/-!
# Random exponents: the exact bound, up to one inequality on a compact range

Let `a 0, …, a (N - 1)` be positive numbers. With independent fair signs `ε j` and independent exponents
`t j`, uniform on `[0, 1]`, the mean number of zeros of `∑ ε j * a j * x ^ t j` in `(0, ∞)` is at most
`1/2 + … + 1/N` (`expectedRoots_le`), provided that `CompactRange` holds: the inequality
`Fc + (9/10) JJ ≤ 1 + (9/10) qq` for magnitudes in a compact range. Everything outside this range and the
way from the inequality to the zeros is proved.
-/

open MeasureTheory Finset

namespace Shepp

variable {m N : ℕ}

/-- The main inequality for the magnitudes `b`. -/
def MainIneq (b : Fin (m + 2) → ℝ) : Prop := Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b

/-- The main inequality for `b 0 ≥ b 1 = 1 ≥ b 2 ≥ …`, where `s` is the norm of the magnitudes from `b 2`
on and `(s, b 0)` lies in one of two ranges. -/
def CompactRange : Prop :=
  ∀ (m : ℕ) (b : Fin (m + 3) → ℝ), Generic b → Antitone b → b 1 = 1 →
    (1 / 5 ≤ √(∑ j, small b j ^ 2) ∧ √(∑ j, small b j ^ 2) ≤ 9 / 4 ∧ b 0 ≤ 3 ∨
      9 / 4 ≤ √(∑ j, small b j ^ 2) ∧ b 0 ≤ 5 / 4 * √(∑ j, small b j ^ 2)) → MainIneq b

theorem wFacts {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) : WFacts c where
  W1 := le_integral_abs hc
  W2 := integral_abs_le hc
  W3 := integral_lin_sq c
  W4 := integral_lin_four_le c
  W5 := dens_mul_norm_le hc
  W6 h x := by
    have := dens_mul_norm_le_half hc h x
    norm_num at this ⊢
    exact this

theorem small_pos {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (j : Fin m) : 0 < small b j := by
  rw [Rows.small_apply]; exact hb _

/-- The main inequality for all generic decreasing magnitudes. -/
theorem mainIneq (H : CompactRange) : ∀ (m : ℕ) (b : Fin (m + 2) → ℝ), Generic b → Antitone b →
    Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b
  | 0, _, hb, hanti => main_two hb hanti
  | m + 1, b, hb, hanti => by
    have h1 : 0 < b 1 := hb.1 1
    have hr : 0 < (b 1)⁻¹ := inv_pos.2 h1
    refine main_scale hr ?_
    have hb' := hb.scale hr
    have ha' := antitone_scale hanti hr
    have h1' : (fun j => (b 1)⁻¹ * b j) 1 = 1 := inv_mul_cancel₀ h1.ne'
    exact main_of_ranges hb' ha' h1' (wFacts (small_pos hb'.1))
      (fun h2 h3 _ h4 => H m _ hb' ha' h1' (Or.inl ⟨h2, h3, h4⟩))
      (fun h2 _ h3 => H m _ hb' ha' h1' (Or.inr ⟨h2, h3⟩))

theorem Generic.perm {b : Fin N → ℝ} (hb : Generic b) (σ : Equiv.Perm (Fin N)) :
    Generic fun j => b (σ j) := by
  refine ⟨fun j => hb.1 _, fun c hc h => ?_⟩
  refine hb.2 (fun j => c (σ.symm j)) (fun h' => hc (funext fun j => ?_)) ?_
  · have := congrFun h' (σ j)
    simpa using this
  · rw [← Equiv.sum_comp σ, ← h]
    exact sum_congr rfl fun j _ => by rw [Equiv.symm_apply_apply]

/-- The bound for the mean number of passages, for generic magnitudes in any order. -/
theorem meanCross_le (H : CompactRange) (b : Fin (m + 1) → ℝ) (hb : Generic b) :
    2 * meanCross b ≤ harm m := by
  set σ := Tuple.sort fun j => -b j with hσ
  have hanti : Antitone fun j => b (σ j) := fun i j hij =>
    neg_le_neg_iff.1 (Tuple.monotone_sort (fun j => -b j) hij)
  have h1 := bound_of_main (fun _ b => meanCross b) (fun b => meanCross_one b)
    (fun m hm b hb => meanCross_succ hm hb) (mainIneq H) m _ (hb.perm σ) hanti
  have h2 := Lam_nonneg fun j => b (σ j)
  have h3 : meanCross (fun j => b (σ j)) = meanCross b := meanCross_perm σ b
  have h4 : 2 * meanCross (fun j => b (σ j)) + 9 / 19 * Lam (fun j => b (σ j)) ≤ harm m := h1
  rw [h3] at h4
  linarith

/-! ### Signs and exponents -/

/-- The uniform law on `[0, 1]`. -/
noncomputable abbrev unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- The mean number of zeros in `(0, ∞)` of `∑ ε j * a j * x ^ t j`, `ε j` independent fair signs and `t j`
independent and uniform on `[0, 1]`. -/
noncomputable def expectedRoots (a : Fin N → ℝ) : ENNReal :=
  (∑ e : Fin N → Bool, ∫⁻ t, ({x ∈ Set.Ioi (0 : ℝ) | ∑ j, sg (e j) * a j * x ^ t j = 0}.encard : ENNReal)
    ∂(Measure.pi fun _ : Fin N => unitLaw)) / 2 ^ N

theorem map_unif_half (e : Bool) : unif.map (fun u => (1 + sg e * u) / 2) = unitLaw := by
  have hs : sg e = 1 ∨ sg e = -1 := ContinuousModel.sg_cases e
  have hm : Measurable fun u : ℝ => (1 + sg e * u) / 2 := by fun_prop
  refine Measure.ext fun S hS => ?_
  have h2 : (2 : ENNReal) * unif ((fun u : ℝ => (1 + sg e * u) / 2) ⁻¹' S) = 2 * unitLaw S := by
    have h0 : (fun u : ℝ => (1 + sg e * u) / 2) ⁻¹' S ∩ Set.Icc (-1) 1
        = (fun u : ℝ => (1 + sg e * u) / 2) ⁻¹' (S ∩ Set.Icc 0 1) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      refine and_congr_right fun _ => ?_
      rcases hs with h | h <;> rw [h] <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [unif, smul_apply, Measure.restrict_apply (hm hS), h0, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, unitLaw, Measure.restrict_apply hS]
    have h3 : (fun u : ℝ => (1 + sg e * u) / 2) = fun u => (sg e / 2) * u + 1 / 2 := by
      funext u; ring
    have h4 : (fun u : ℝ => (sg e / 2) * u + 1 / 2) ⁻¹' (S ∩ Set.Icc 0 1)
        = (fun u : ℝ => (sg e / 2) * u) ⁻¹' ((fun x : ℝ => x + 1 / 2) ⁻¹' (S ∩ Set.Icc 0 1)) := rfl
    have h5 : sg e / 2 ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
    rw [h3, h4, Real.volume_preimage_mul_left h5, measure_preimage_add_right]
    congr 1
    rcases hs with h | h <;> rw [h] <;> norm_num
  rw [Measure.map_apply hm hS]
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h2

/-- One sign vector: the part of the cube with the signs `e`. -/
theorem lintegral_orth (e : Fin N → Bool) (F : (Fin N → ℝ) → ENNReal) :
    ∫⁻ w in Key.orth e, F w ∂cube N
      = (∫⁻ t, F (fun j => sg (e j) * (1 - t j)) ∂(Measure.pi fun _ : Fin N => unitLaw)) / 2 ^ N := by
  have h2 : (2 : ENNReal) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2' : (2 : ENNReal) ^ N ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  -- both sides as integrals over the cube
  have hem : MeasurableEmbedding (Key.mirror e) :=
    (MeasurableEquiv.piCongrRight fun j => ((Homeomorph.subLeft (sg (e j))).trans
      (Homeomorph.mulRight₀ (2 : ℝ)⁻¹ (by norm_num))).toMeasurableEquiv).measurableEmbedding
  have h1 : ∫⁻ u, F (Key.mirror e u) ∂cube N = 2 ^ N * ∫⁻ w in Key.orth e, F w ∂cube N := by
    rw [← hem.lintegral_map, Key.map_mirror, lintegral_smul_measure, smul_eq_mul]
  have hmp : (cube N).map (fun u j => (1 + sg (e j) * u j) / 2) = Measure.pi fun _ : Fin N => unitLaw := by
    have := Measure.pi_map_pi (μ := fun _ : Fin N => unif) (f := fun j u => (1 + sg (e j) * u) / 2)
      fun j => (by fun_prop : Measurable fun u : ℝ => (1 + sg (e j) * u) / 2).aemeasurable
    exact this.trans (congrArg Measure.pi (funext fun j => map_unif_half (e j)))
  have hem' : MeasurableEmbedding fun (u : Fin N → ℝ) j => (1 + sg (e j) * u j) / 2 := by
    have h5 : ∀ j, sg (e j) ≠ 0 := fun j => by
      rcases ContinuousModel.sg_cases (e j) with h | h <;> rw [h] <;> norm_num
    exact (MeasurableEquiv.piCongrRight fun j => (((Homeomorph.mulLeft₀ (sg (e j)) (h5 j)).trans
      (Homeomorph.addLeft 1)).trans (Homeomorph.mulRight₀ (2 : ℝ)⁻¹ (by norm_num))).toMeasurableEquiv
      ).measurableEmbedding
  have h3 : ∫⁻ t, F (fun j => sg (e j) * (1 - t j)) ∂(Measure.pi fun _ : Fin N => unitLaw)
      = ∫⁻ u, F (Key.mirror e u) ∂cube N := by
    rw [← hmp, hem'.lintegral_map]
    refine lintegral_congr fun u => congrArg F (funext fun j => ?_)
    simp only [Key.mirror]
    rcases ContinuousModel.sg_cases (e j) with h | h <;> rw [h] <;> ring
  rw [h3, h1, mul_comm, ENNReal.mul_div_cancel_right h2 h2']

theorem lintegral_cube_signs (F : (Fin N → ℝ) → ENNReal) :
    ∫⁻ w, F w ∂cube N = (∑ e : Fin N → Bool,
      ∫⁻ t, F (fun j => sg (e j) * (1 - t j)) ∂(Measure.pi fun _ : Fin N => unitLaw)) / 2 ^ N := by
  have h1 : (⋃ e : Fin N → Bool, Key.orth e) = Set.univ := Set.eq_univ_of_forall fun w =>
    Set.mem_iUnion.2 ⟨fun j => decide (0 < w j), Key.mem_orth.2 fun j => by simp⟩
  have h2 : Pairwise (Function.onFun Disjoint fun e : Fin N → Bool => Key.orth e) := fun e e' hne =>
    Set.disjoint_left.2 fun w hw hw' => hne (funext fun j => by
      have := (Key.mem_orth.1 hw j).trans (Key.mem_orth.1 hw' j).symm
      exact Bool.eq_iff_iff.2 this)
  have h3 : ∫⁻ w, F w ∂cube N = ∑ e : Fin N → Bool, ∫⁻ w in Key.orth e, F w ∂cube N := by
    have h4 := lintegral_iUnion (μ := cube N) (fun e => Key.measurableSet_orth e) h2 F
    rw [h1, Measure.restrict_univ, tsum_fintype] at h4
    exact h4
  rw [h3]
  simp only [lintegral_orth, div_eq_mul_inv]
  rw [← Finset.sum_mul]

/-- The mean number of zeros as an integral over the cube. -/
theorem expectedRoots_eq (a : Fin N → ℝ) :
    expectedRoots a = ∫⁻ w, ({x ∈ Set.Ioi (0 : ℝ) | expSum a w x = 0}.encard : ENNReal) ∂cube N := by
  rw [lintegral_cube_signs, expectedRoots]
  refine congrArg (fun x : ENNReal => x / 2 ^ N) (sum_congr rfl fun e _ => ?_)
  have hae : ∀ᵐ t ∂(Measure.pi fun _ : Fin N => unitLaw), ∀ j, 0 < 1 - t j := by
    refine ae_all_iff.2 fun j => ?_
    have h1 : ∀ᵐ x ∂unitLaw, 0 < 1 - x := by
      have h2 : ∀ᵐ x ∂unitLaw, x ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      have h3 : ∀ᵐ x ∂unitLaw, x ≠ 1 := ae_restrict_of_ae (Measure.ae_ne volume 1)
      filter_upwards [h2, h3] with x h2 h3
      have := lt_of_le_of_ne h2.2 h3
      linarith
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => unitLaw) j).ae h1
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with t ht
  have h : ∀ x : ℝ, expSum a (fun j => sg (e j) * (1 - t j)) x = ∑ j, sg (e j) * a j * x ^ t j := by
    intro x
    refine sum_congr rfl fun j _ => ?_
    have h1 := ht j
    beta_reduce
    rcases ContinuousModel.sg_cases (e j) with h | h
    · rw [h, one_mul, ContinuousModel.sn_of_nonneg h1.le, abs_of_pos h1]
      ring_nf
    · rw [h, ContinuousModel.sn_of_neg (by linarith), neg_one_mul, abs_neg, abs_of_pos h1]
      ring_nf
  simp only [h]

/-- **The exact bound for random exponents, if the main inequality holds on the compact range.** For
`N = m + 1` terms with arbitrary positive magnitudes the mean number of positive zeros is at most
`1/2 + … + 1/N`. -/
theorem expectedRoots_le (H : CompactRange) (a : Fin (m + 1) → ℝ) (ha : ∀ j, 0 < a j) :
    expectedRoots a ≤ ENNReal.ofReal (∑ s ∈ range m, 1 / ((s : ℝ) + 2)) := by
  rw [expectedRoots_eq]
  exact final_upper (by omega) ha fun b' hb' => meanCross_le H b' hb'

end Shepp
