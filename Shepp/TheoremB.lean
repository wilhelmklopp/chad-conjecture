import Shepp.Main
import Shepp.Upper
import Shepp.RecordsUpper

/-!
# Theorem B: the value `2 (H_{n+1} - 1)` for fixed degree

For fixed `n` and coefficients `± exp (- exp (M U))`, `U` uniform on `[0, 1]`, the expected number of
real zeros tends to `2 (H_{n+1} - 1)` as `M → ∞`.
-/

open MeasureTheory Finset Filter

namespace Shepp

variable {n : ℕ}

/-- The coefficient of Theorem B as a function of the uniform variable on `[-1, 1]`. -/
noncomputable def single (M x : ℝ) : ℝ := piece 0 M x

/-- The law of a coefficient `± exp (- exp (M U))`, `U` uniform on `[0, 1]`, with a fair sign. -/
noncomputable def singleLaw (M : ℝ) : Measure ℝ := unif.map (single M)

theorem measurable_single (M : ℝ) : Measurable (single M) := measurable_piece 0 M

instance (M : ℝ) : IsProbabilityMeasure (singleLaw M) := by
  unfold singleLaw
  constructor
  rw [Measure.map_apply (measurable_single M) MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem singleLaw_symmetric (M : ℝ) : (singleLaw M).map (fun x => -x) = singleLaw M := by
  unfold singleLaw
  rw [Measure.map_map measurable_neg (measurable_single M)]
  have : (fun x : ℝ => -x) ∘ single M = single M ∘ fun x => -x := by
    funext x; simp only [Function.comp, single, piece_neg]
  rw [this, ← Measure.map_map (measurable_single M) measurable_neg,
    show unif.map (fun x => -x) = unif from Measure.map_neg_eq_self unif]

theorem singleLaw_absolutelyContinuous {M : ℝ} (hM : M ≠ 0) : singleLaw M ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [singleLaw, Measure.map_apply (measurable_single M) hN]
  refine unif_absolutelyContinuous ?_
  refine measure_mono_null (t := {0} ∪ {x | x ≠ 0 ∧ piece 0 M x ∈ N}) ?_
    (measure_union_null (by simp) (volume_piece_preimage 0 hM hN0))
  intro x hx
  by_cases h : x = 0
  · left; exact h
  · right; exact ⟨h, hx⟩

theorem abs_single {M x : ℝ} (hx : x ≠ 0) : |single M x| = Real.exp (0 - Real.exp (M * |x|)) :=
  abs_piece 0 M hx

/-- Lower bound: the case of a single block in `block_bound`. -/
theorem singleLaw_ge {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hMδ : ((n : ℝ) + 2) ^ 2 ≤ Real.exp (M * δ)) :
    2 * ((1 - 2 * (n + 1) ^ 2 * δ) * ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1)
      ≤ expectedZeros (singleLaw M) n := by
  have h := block_bound (n := n) (measurable_single M) (piece_neg 0 M) one_pos le_rfl le_rfl
    zero_le_one hδ hM hMδ (H := 0) (fun x hx _ => abs_single (abs_pos.1 hx))
    (fun x hx hx1 => absurd hx1 (not_le.2 hx))
  rw [Real.log_one, mul_zero, zero_add, add_zero] at h
  exact h

/-- On the good event the number of zeros is at most the number of sign changes. -/
theorem ncard_le_of_good {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hMδ : 8 * ((n : ℝ) + 2) ^ 3 ≤ Real.exp (M * δ))
    {u : Fin (n + 1) → ℝ} (hu : u ∈ good n 0 δ) :
    (realZeros (single M ∘ u)).ncard
      ≤ signChanges (suf 1 u) (single M ∘ u) + signChanges (suf 1 u) (alt (single M ∘ u))
        + signChanges (pre 1 u) (single M ∘ u) + signChanges (pre 1 u) (alt (single M ∘ u)) := by
  have hmono : ∀ i l, Real.exp (M * |u i|) < Real.exp (M * |u l|) ↔ |u i| < |u l| := by
    intro i l
    rw [Real.exp_lt_exp, mul_lt_mul_iff_right₀ hM]
  refine ncard_le_signChanges (single M ∘ u) (fun l => Real.exp (M * |u l|)) 0
    (fun l => abs_single (abs_pos.1 (hu.1 l)))
    (fun l => Real.one_le_exp (mul_nonneg hM.le (abs_nonneg _))) ?_ ?_ _ _ ?_ ?_
  · intro i l hil h
    have h1 := hu.2.1 i l hil
    rw [mul_left_cancel₀ hM.ne' (Real.exp_injective h), sub_self, abs_zero] at h1
    linarith
  · intro i l hil
    have h2 := (hmono i l).1 hil
    have hne : i ≠ l := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    have h1 := hu.2.1 i l hne
    rw [abs_of_neg (by linarith)] at h1
    calc 8 * ((n : ℝ) + 2) ^ 3 * Real.exp (M * |u i|)
        ≤ Real.exp (M * δ) * Real.exp (M * |u i|) :=
          mul_le_mul_of_nonneg_right hMδ (Real.exp_pos _).le
      _ = Real.exp (M * (δ + |u i|)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hM.le)
  · intro j
    simp only [suf, mem_filter, mem_univ, true_and, hmono]
    exact and_iff_right (hu.2.2 j)
  · intro j
    simp only [pre, mem_filter, mem_univ, true_and, hmono]
    exact and_iff_right (hu.2.2 j)

theorem singleLaw_le {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hMδ : 8 * ((n : ℝ) + 2) ^ 3 ≤ Real.exp (M * δ)) :
    expectedZeros (singleLaw M) n
      ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1 + 2 * (n + 1) ^ 2 * δ)
        + n * (2 * (n + 1) ^ 2 * δ) := by
  have hε : (Measure.pi fun _ : Fin (n + 1) => unif).real (good n 0 δ)ᶜ
      ≤ 2 * (n + 1) ^ 2 * δ := by
    have := prob_good_compl (n := n) (le_refl (0 : ℝ)) zero_le_one hδ
    rwa [mul_zero, zero_add] at this
  obtain ⟨hint, hle⟩ := integral_signChanges_le (n := n) unif (single M) (measurable_single M)
    (piece_neg 0 M) (q := 1) (good n 0 δ) (measurableSet_good 0 δ) (good_perm 0 δ) (good_flip 0 δ)
    (fun u hu l => abs_pos.1 (by
      rw [abs_single (abs_pos.1 (hu.1 l))]; exact Real.exp_pos _))
    (fun u hu l => hu.2.2 l) hε
  have hN := integrable_ncard (n := n) (measurable_single M)
  rw [singleLaw, expectedZeros_map (measurable_single M),
    ← integral_add_compl (measurableSet_good (n := n) 0 δ) hN]
  refine add_le_add (le_trans ?_ hle) ?_
  · exact setIntegral_mono_on hN.integrableOn hint (measurableSet_good 0 δ)
      fun u hu => Nat.cast_le.2 (ncard_le_of_good hδ hM hMδ hu)
  · calc ∫ u in (good n 0 δ)ᶜ, ((realZeros (single M ∘ u)).ncard : ℝ)
            ∂(Measure.pi fun _ : Fin (n + 1) => unif)
        ≤ ∫ _ in (good n 0 δ)ᶜ, (n : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => unif) :=
          integral_mono hN.integrableOn (integrable_const _)
            fun u => Nat.cast_le.2 (ncard_realZeros_le _)
      _ = (Measure.pi fun _ : Fin (n + 1) => unif).real (good n 0 δ)ᶜ * n := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 2 * (n + 1) ^ 2 * δ * n := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)
      _ = _ := by ring

/-- **Theorem B.** For fixed `n`, the expected number of distinct real zeros of a polynomial of
degree `n` with independent coefficients `± exp (- exp (M U))` tends to `2 (H_{n+1} - 1)` as
`M → ∞`, where `H_{n+1} = 1 + 1/2 + … + 1/(n+1)`. -/
theorem tendsto_expectedZeros_singleLaw (n : ℕ) :
    Tendsto (fun M => expectedZeros (singleLaw M) n) atTop
      (nhds (2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1))) := by
  set S := ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1)
  have hsq : Tendsto (fun M : ℝ => 1 / √M) atTop (nhds 0) := by
    simp only [one_div]
    exact Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  have hlow : Tendsto (fun M : ℝ => 2 * ((1 - 2 * ((n : ℝ) + 1) ^ 2 * (1 / √M)) * S - 1)) atTop
      (nhds (2 * (S - 1))) := by
    have := (((hsq.const_mul (2 * ((n : ℝ) + 1) ^ 2)).const_sub 1).mul_const S).sub_const 1
      |>.const_mul 2
    simpa using this
  have hup : Tendsto (fun M : ℝ => 2 * (S - 1 + 2 * ((n : ℝ) + 1) ^ 2 * (1 / √M))
      + n * (2 * ((n : ℝ) + 1) ^ 2 * (1 / √M))) atTop (nhds (2 * (S - 1))) := by
    have h1 := hsq.const_mul (2 * ((n : ℝ) + 1) ^ 2)
    have := ((h1.const_add (S - 1)).const_mul 2).add (h1.const_mul (n : ℝ))
    simpa using this
  have hbig : ∀ᶠ M : ℝ in atTop, 0 < M ∧ 8 * ((n : ℝ) + 2) ^ 3 ≤ Real.exp (M * (1 / √M)) := by
    filter_upwards [eventually_gt_atTop 0,
      (Real.tendsto_exp_atTop.comp Real.tendsto_sqrt_atTop).eventually_ge_atTop
        (8 * ((n : ℝ) + 2) ^ 3)] with M h1 h2
    refine ⟨h1, ?_⟩
    rw [mul_one_div, Real.div_sqrt]
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hbig] with M hM
    refine singleLaw_ge (by have := Real.sqrt_pos.2 hM.1; positivity) hM.1.le (le_trans ?_ hM.2)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [pow_nonneg hn 3, pow_nonneg hn 2]
  · filter_upwards [hbig] with M hM
    exact singleLaw_le (by have := Real.sqrt_pos.2 hM.1; positivity) hM.1 hM.2

/-- No bound for `E N_n` below `2 (H_{n+1} - 1)` can hold for all symmetric laws with a density. -/
theorem exists_law_gt (n : ℕ) {c : ℝ}
    (hc : c < 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.map (fun x => -x) = μ ∧ μ ≪ volume ∧
      c < expectedZeros μ n := by
  obtain ⟨M, h1, h2⟩ := (((tendsto_expectedZeros_singleLaw n).eventually (lt_mem_nhds hc)).and
    (eventually_gt_atTop 0)).exists
  exact ⟨singleLaw M, inferInstance, singleLaw_symmetric M,
    singleLaw_absolutelyContinuous h2.ne', h1⟩

end Shepp
