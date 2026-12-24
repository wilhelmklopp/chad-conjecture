import Shepp.Zeros
import Shepp.Records
import Shepp.Measurability

/-!
# The bound for one degree

`unif` is the uniform law on `[-1, 1]`. If `φ` is odd and `|φ x| = exp (H - exp (M |x|))` for
`q' < |x| ≤ q`, while `|φ x|` is much smaller for `|x| > q`, then a random polynomial of degree `n`
with coefficients `φ (u l)`, `u l` independent with law `unif`, has on average at least
`2 ((1 - ε) H_{n+1} - log (1 / q) - 1)` real zeros. Here `ε = (n + 1) q' + 2 (n + 1)² δ` bounds the
probability that a coordinate is below `q'` or two are closer than `δ`, and `exp (M δ) ≥ (n + 2)²`.
-/

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

namespace Shepp

/-- The uniform law on `[-1, 1]`. -/
noncomputable def unif : Measure ℝ := (2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Icc (-1) 1)

instance : IsProbabilityMeasure unif := by
  constructor
  rw [unif, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : unif.IsNegInvariant := by
  constructor
  refine Measure.ext fun s hs => ?_
  show unif.map (fun x => -x) s = unif s
  have hpre : (fun x : ℝ => -x) ⁻¹' s ∩ Set.Icc (-1) 1
      = (fun x : ℝ => -x) ⁻¹' (s ∩ Set.Icc (-1) 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
  rw [Measure.map_apply measurable_neg hs, unif, smul_apply, smul_apply,
    Measure.restrict_apply (measurable_neg hs), Measure.restrict_apply hs, hpre]
  congr 1
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
    (hs.inter measurableSet_Icc).nullMeasurableSet

theorem unif_absolutelyContinuous : unif ≪ volume :=
  (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict

theorem unif_le (s : Set ℝ) : unif s ≤ 2⁻¹ * volume s := by
  rw [unif, smul_apply, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_apply_le _ _) _

theorem unif_real_abs_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : unif.real {x | |x| ≤ q} = q := by
  have : {x : ℝ | |x| ≤ q} ∩ Set.Icc (-1) 1 = Set.Icc (-q) q := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by linarith [h.1], by linarith [h.2]⟩
  rw [measureReal_def, unif, smul_apply,
    Measure.restrict_apply (measurableSet_le measurable_abs measurable_const), this,
    Real.volume_Icc, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  norm_num
  ring

theorem unif_abs_sub_lt (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    unif {x | |(|c| - |x|)| < δ} ≤ ENNReal.ofReal (2 * δ) := by
  have hsub : {x : ℝ | |(|c| - |x|)| < δ}
      ⊆ Set.Ioo (|c| - δ) (|c| + δ) ∪ Set.Ioo (-|c| - δ) (-|c| + δ) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, abs_lt] at hx
    simp only [Set.mem_union, Set.mem_Ioo]
    rcases le_total 0 x with h | h
    · left; rw [abs_of_nonneg h] at hx; constructor <;> linarith [hx.1, hx.2]
    · right; rw [abs_of_nonpos h] at hx; constructor <;> linarith [hx.1, hx.2]
  have hvol : volume {x : ℝ | |(|c| - |x|)| < δ} ≤ ENNReal.ofReal (4 * δ) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (unif_le _).trans ((mul_le_mul_right hvol _).trans (le_of_eq ?_))
  have : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [this, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

variable {n : ℕ}

/-- The good event: no coordinate in `[-q', q']`, all `|u l|` at distance at least `δ`, and all
coordinates in `[-1, 1]` (which has probability one). -/
def good (n : ℕ) (q' δ : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {u | (∀ l, q' < |u l|) ∧ (∀ i l, i ≠ l → δ ≤ |(|u i| - |u l|)|) ∧ ∀ l, |u l| ≤ 1}

theorem measurableSet_good (q' δ : ℝ) : MeasurableSet (good n q' δ) := by
  unfold good
  refine MeasurableSet.inter (s₁ := {u : Fin (n + 1) → ℝ | ∀ l, q' < |u l|})
    (s₂ := {u | (∀ i l, i ≠ l → δ ≤ |(|u i| - |u l|)|) ∧ ∀ l, |u l| ≤ 1}) ?_
    (MeasurableSet.inter (s₁ := {u : Fin (n + 1) → ℝ | ∀ i l, i ≠ l → δ ≤ |(|u i| - |u l|)|})
      (s₂ := {u | ∀ l, |u l| ≤ 1}) ?_ ?_)
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_lt measurable_const
      (measurable_abs.comp (measurable_pi_apply l))
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_abs.comp
        ((measurable_abs.comp (measurable_pi_apply i)).sub
          (measurable_abs.comp (measurable_pi_apply l))))
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_le
      (measurable_abs.comp (measurable_pi_apply l)) measurable_const

theorem good_perm (q' δ : ℝ) (σ : Equiv.Perm (Fin (n + 1))) :
    ∀ u ∈ good n q' δ, u ∘ σ ∈ good n q' δ := fun _ hu =>
  ⟨fun l => hu.1 (σ l), fun _ _ hil => hu.2.1 _ _ (σ.injective.ne hil), fun l => hu.2.2 (σ l)⟩

theorem good_flip (q' δ : ℝ) (j : Fin (n + 1)) :
    ∀ u ∈ good n q' δ, Function.update u j (-u j) ∈ good n q' δ := fun u hu => by
  have : ∀ l, |Function.update u j (-u j) l| = |u l| := by
    intro l
    by_cases h : l = j
    · subst h; rw [Function.update_self, abs_neg]
    · rw [Function.update_of_ne h]
  exact ⟨fun l => by rw [this]; exact hu.1 l,
    fun i l hil => by rw [this, this]; exact hu.2.1 i l hil, fun l => by rw [this]; exact hu.2.2 l⟩

/-- Two coordinates have close absolute values with probability at most `2 δ`. -/
theorem prob_close {i l : Fin (n + 1)} (hil : i ≠ l) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin (n + 1) => unif) {u | |(|u i| - |u l|)| < δ}
      ≤ ENNReal.ofReal (2 * δ) := by
  have hind : iIndepFun (fun (k : Fin (n + 1)) (u : Fin (n + 1) → ℝ) => u k)
      (Measure.pi fun _ : Fin (n + 1) => unif) :=
    iIndepFun_pi (X := fun _ : Fin (n + 1) => (id : ℝ → ℝ)) fun _ => aemeasurable_id
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply l).aemeasurable).1 (hind.indepFun hil)
  have hm : ∀ k : Fin (n + 1), (Measure.pi fun _ : Fin (n + 1) => unif).map (fun u => u k) = unif :=
    fun k => (measurePreserving_eval (fun _ : Fin (n + 1) => unif) k).map_eq
  rw [hm, hm] at h2
  have hS : MeasurableSet {p : ℝ × ℝ | |(|p.1| - |p.2|)| < δ} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h3 : (Measure.pi fun _ : Fin (n + 1) => unif) {u | |(|u i| - |u l|)| < δ}
      = (unif.prod unif) {p : ℝ × ℝ | |(|p.1| - |p.2|)| < δ} := by
    rw [← h2, Measure.map_apply (by fun_prop) hS]; rfl
  rw [h3, Measure.prod_apply hS]
  calc ∫⁻ c, unif (Prod.mk c ⁻¹' {p : ℝ × ℝ | |(|p.1| - |p.2|)| < δ}) ∂unif
      ≤ ∫⁻ _, ENNReal.ofReal (2 * δ) ∂unif := lintegral_mono fun c => unif_abs_sub_lt c hδ
    _ = ENNReal.ofReal (2 * δ) := by simp

theorem prob_good_compl {q' δ : ℝ} (h0 : 0 ≤ q') (h1 : q' ≤ 1) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin (n + 1) => unif).real (good n q' δ)ᶜ
      ≤ (n + 1) * q' + 2 * (n + 1) ^ 2 * δ := by
  set P := Measure.pi fun _ : Fin (n + 1) => unif
  have hone : ∀ᵐ u ∂P, ∀ l, |u l| ≤ 1 := by
    refine ae_all_iff.2 fun l => ?_
    have h1 : ∀ᵐ x ∂unif, |x| ≤ 1 := by
      refine Measure.ae_smul_measure ?_ _
      exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => abs_le.2 hx
    exact (measurePreserving_eval (fun _ : Fin (n + 1) => unif) l).quasiMeasurePreserving.ae h1
  have hsub : (good n q' δ)ᶜ ≤ᵐ[P] ((⋃ l ∈ (univ : Finset (Fin (n + 1))), {u | |u l| ≤ q'})
      ∪ ⋃ p ∈ (univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 ≠ p.2),
          {u | |(|u p.1| - |u p.2|)| < δ} : Set (Fin (n + 1) → ℝ)) := by
    filter_upwards [hone] with u hu1 hu
    replace hu : u ∉ good n q' δ := hu
    simp only [good, Set.mem_ofPred_eq, hu1, implies_true, and_true, not_and_or, not_forall, not_lt,
      not_le] at hu
    rcases hu with ⟨l, hl⟩ | ⟨i, l, hil, h⟩
    · left; exact Set.mem_biUnion (mem_univ l) hl
    · right
      exact Set.mem_biUnion (x := (i, l)) (by simp [hil]) h
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    have : ∀ l : Fin (n + 1), P.real {u | |u l| ≤ q'} = q' := by
      intro l
      have := (measurePreserving_eval (fun _ : Fin (n + 1) => unif) l).measureReal_preimage
        (s := {x | |x| ≤ q'}) (measurableSet_le measurable_abs measurable_const).nullMeasurableSet
      rw [unif_real_abs_le h0 h1] at this
      exact this
    simp [this]
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    have : ∀ p ∈ univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 ≠ p.2,
        P.real {u | |(|u p.1| - |u p.2|)| < δ} ≤ 2 * δ := by
      intro p hp
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) (prob_close (mem_filter.1 hp).2 hδ)
    refine (sum_le_card_nsmul _ _ _ this).trans ?_
    rw [nsmul_eq_mul]
    have hc : (#(univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 ≠ p.2) : ℝ)
        ≤ ((n : ℝ) + 1) ^ 2 := by
      have := card_filter_le (univ : Finset (Fin (n + 1) × Fin (n + 1))) fun p => p.1 ≠ p.2
      rw [card_univ, Fintype.card_prod, Fintype.card_fin] at this
      calc _ ≤ (((n + 1) * (n + 1) : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
    calc _ ≤ ((n : ℝ) + 1) ^ 2 * (2 * δ) := mul_le_mul_of_nonneg_right hc (by linarith)
      _ = _ := by ring

/-- On the good event the sign changes along the records are bounded by the number of zeros. -/
theorem signChanges_le_of_good {φ : ℝ → ℝ} {q q' δ M H : ℝ} (hq1 : q ≤ 1) (hM : 0 ≤ M)
    (hMδ : ((n : ℝ) + 2) ^ 2 ≤ Real.exp (M * δ))
    (h1 : ∀ x, q' < |x| → |x| ≤ q → |φ x| = Real.exp (H - Real.exp (M * |x|)))
    (h2 : ∀ x, q < |x| → |x| ≤ 1 → φ x ≠ 0 ∧ |φ x| ≤ Real.exp (H - ((n : ℝ) + 2) ^ 2 * Real.exp M))
    {u : Fin (n + 1) → ℝ} (hu : u ∈ good n q' δ) :
    signChanges (suf q u) (φ ∘ u) + signChanges (suf q u) (alt (φ ∘ u))
        + signChanges (pre q u) (φ ∘ u) + signChanges (pre q u) (alt (φ ∘ u))
      ≤ (realZeros (φ ∘ u)).ncard := by
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hne : ∀ l, 0 < |φ (u l)| := by
    intro l
    rcases le_or_gt |u l| q with h | h
    · rw [h1 _ (hu.1 l) h]; exact Real.exp_pos _
    · exact abs_pos.2 (h2 _ h (hu.2.2 l)).1
  set E : Fin (n + 1) → ℝ := fun l => H - Real.log |φ (u l)| with hE
  have e1 : ∀ l, |u l| ≤ q → E l = Real.exp (M * |u l|) := by
    intro l h
    simp only [hE]
    rw [h1 _ (hu.1 l) h, Real.log_exp]; ring
  have e2 : ∀ l, q < |u l| → ((n : ℝ) + 2) ^ 2 * Real.exp M ≤ E l := by
    intro l h
    have := Real.log_le_log (hne l) (h2 _ h (hu.2.2 l)).2
    rw [Real.log_exp] at this
    simp only [hE]; linarith
  have e3 : ∀ j l, |u j| ≤ q → |u j| < |u l| → ((n : ℝ) + 2) ^ 2 * E j ≤ E l := by
    intro j l hj hjl
    have hjl' : j ≠ l := fun h => by rw [h] at hjl; exact lt_irrefl _ hjl
    rcases le_or_gt |u l| q with h | h
    · rw [e1 j hj, e1 l h]
      have hd := hu.2.1 j l hjl'
      rw [abs_of_neg (by linarith)] at hd
      calc ((n : ℝ) + 2) ^ 2 * Real.exp (M * |u j|)
          ≤ Real.exp (M * δ) * Real.exp (M * |u j|) :=
            mul_le_mul_of_nonneg_right hMδ (Real.exp_pos _).le
        _ = Real.exp (M * (δ + |u j|)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hM)
    · refine le_trans ?_ (e2 l h)
      rw [e1 j hj]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      calc M * |u j| ≤ M * 1 := mul_le_mul_of_nonneg_left (hj.trans hq1) hM
        _ = M := mul_one M
  have e4 : ∀ l, |u l| ≤ q → 1 ≤ E l := by
    intro l h
    rw [e1 l h]
    exact Real.one_le_exp (mul_nonneg hM (abs_nonneg _))
  refine signChanges_le_ncard (φ ∘ u) E H ?_ ?_ _ _ ?_ ?_
  · intro l
    simp only [hE, Function.comp]
    rw [sub_sub_cancel, Real.exp_log (hne l)]
  · intro l
    rcases le_or_gt |u l| q with h | h
    · linarith [e4 l h]
    · exact le_trans (by positivity) (e2 l h)
  · intro j hj
    simp only [suf, mem_filter, mem_univ, true_and] at hj
    exact ⟨e4 j hj.1, fun l hl => e3 j l hj.1 (hj.2 l hl)⟩
  · intro j hj
    simp only [pre, mem_filter, mem_univ, true_and] at hj
    exact ⟨e4 j hj.1, fun l hl => e3 j l hj.1 (hj.2 l hl)⟩

theorem expectedZeros_map {φ : ℝ → ℝ} (hφ : Measurable φ) :
    expectedZeros (unif.map φ) n
      = ∫ u : Fin (n + 1) → ℝ, ((realZeros (φ ∘ u)).ncard : ℝ) ∂(Measure.pi fun _ => unif) := by
  have : IsProbabilityMeasure (unif.map φ) := by
    constructor
    rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hm : Measurable fun u : Fin (n + 1) → ℝ => φ ∘ u :=
    Measurable.of_eval fun l => hφ.comp (measurable_pi_apply l)
  have hpi : (Measure.pi fun _ : Fin (n + 1) => unif.map φ)
      = (Measure.pi fun _ : Fin (n + 1) => unif).map fun u => φ ∘ u :=
    (Measure.pi_map_pi (μ := fun _ : Fin (n + 1) => unif) (f := fun _ : Fin (n + 1) => φ)
      fun _ => hφ.aemeasurable).symm
  rw [expectedZeros, hpi, integral_map hm.aemeasurable]
  exact ((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp
    measurable_ncard_realZeros).aestronglyMeasurable

theorem integrable_ncard {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Integrable (fun u : Fin (n + 1) → ℝ => ((realZeros (φ ∘ u)).ncard : ℝ))
      (Measure.pi fun _ => unif) := by
  have hm : Measurable fun u : Fin (n + 1) → ℝ => φ ∘ u :=
    Measurable.of_eval fun l => hφ.comp (measurable_pi_apply l)
  refine Integrable.of_bound ((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp
    (measurable_ncard_realZeros.comp hm)).aestronglyMeasurable (n : ℝ) (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast ncard_realZeros_le _

/-- **The bound for one degree.** -/
theorem block_bound {φ : ℝ → ℝ} (hφ : Measurable φ) (hodd : ∀ x, φ (-x) = -φ x)
    {q q' δ M H : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hq'0 : 0 ≤ q') (hq'1 : q' ≤ 1) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hMδ : ((n : ℝ) + 2) ^ 2 ≤ Real.exp (M * δ))
    (h1 : ∀ x, q' < |x| → |x| ≤ q → |φ x| = Real.exp (H - Real.exp (M * |x|)))
    (h2 : ∀ x, q < |x| → |x| ≤ 1 → φ x ≠ 0 ∧ |φ x| ≤ Real.exp (H - ((n : ℝ) + 2) ^ 2 * Real.exp M)) :
    2 * ((1 - ((n + 1) * q' + 2 * (n + 1) ^ 2 * δ)) * ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1)
        + Real.log q - 1) ≤ expectedZeros (unif.map φ) n := by
  have hL2 := le_integral_signChanges (n := n) unif φ hφ hodd hq0 hq1
    (unif_real_abs_le hq0.le hq1) (good n q' δ) (measurableSet_good q' δ)
    (good_perm q' δ) (good_flip q' δ)
    (fun u hu i l hil h => by
      have := hu.2.1 i l hil
      rw [h, sub_self, abs_zero] at this
      linarith)
    (fun u hu l => by
      rcases le_or_gt |u l| q with h | h
      · exact abs_pos.1 (by rw [h1 _ (hu.1 l) h]; exact Real.exp_pos _)
      · exact (h2 _ h (hu.2.2 l)).1)
    (prob_good_compl hq'0 hq'1 hδ)
  refine hL2.trans ?_
  rw [expectedZeros_map hφ]
  have hint := integrable_ncard (n := n) hφ
  calc _ ≤ ∫ u in good n q' δ, ((realZeros (φ ∘ u)).ncard : ℝ) ∂(Measure.pi fun _ => unif) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun u => Nat.cast_nonneg _)
          hint.integrableOn ?_
        refine (ae_restrict_iff' (measurableSet_good q' δ)).2 (ae_of_all _ fun u hu => ?_)
        exact Nat.cast_le.2 (signChanges_le_of_good hq1 hM hMδ h1 h2 hu)
    _ ≤ _ := setIntegral_le_integral hint (ae_of_all _ fun u => Nat.cast_nonneg _)

end Shepp
