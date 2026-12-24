import Shepp.Basic

/-! # Lemma 2 (probabilistic): expected number of sign changes along the records -/

open MeasureTheory Finset

namespace Shepp

variable {n : ℕ}

/-- A finite set of `Fin (n + 1)` has at least `#S - 1` pairs of neighbours. -/
lemma card_le_card_nbrs_add_one (S : Finset (Fin (n + 1))) : #S ≤ #(nbrs S) + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have h1 : S.erase (S.max' hS) ⊆ (nbrs S).image Prod.fst := by
    intro i hi
    rw [mem_erase] at hi
    obtain ⟨hne, hiS⟩ := hi
    have hlt : i < S.max' hS := lt_of_le_of_ne (S.le_max' i hiS) hne
    have hT : (S.filter (i < ·)).Nonempty := ⟨S.max' hS, by simp [S.max'_mem hS, hlt]⟩
    rw [mem_image]
    refine ⟨(i, (S.filter (i < ·)).min' hT), ?_, rfl⟩
    have hmem := (S.filter (i < ·)).min'_mem hT
    rw [mem_filter] at hmem
    simp only [nbrs, mem_filter, mem_product]
    refine ⟨⟨hiS, hmem.1⟩, hmem.2, ?_⟩
    rintro m hm ⟨h1, h2⟩
    exact absurd ((S.filter (i < ·)).min'_le m (by simp [hm, h1])) (not_le.mpr h2)
  have h2 := card_le_card h1
  have h3 := card_image_le (s := nbrs S) (f := Prod.fst)
  rw [card_erase_of_mem (S.max'_mem hS)] at h2
  omega

/-- The cardinality of a finset-valued function as a sum of indicators. -/
lemma card_eq_sum_indicator {Ω α : Type*} [Fintype α] (K : Ω → Finset α) (u : Ω) :
    (#(K u) : ℝ) = ∑ p : α, ({v | p ∈ K v} : Set Ω).indicator (fun _ => (1 : ℝ)) u := by
  classical
  simp [Set.indicator_apply]

lemma integrable_card {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] (μ : Measure Ω)
    [IsFiniteMeasure μ] (K : Ω → Finset α) (hK : ∀ p, MeasurableSet {v | p ∈ K v}) :
    Integrable (fun u => (#(K u) : ℝ)) μ := by
  simp_rw [card_eq_sum_indicator K]
  exact integrable_finsetSum _ fun p _ => (integrable_const 1).indicator (hK p)

lemma setIntegral_card {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] (μ : Measure Ω)
    [IsFiniteMeasure μ] (K : Ω → Finset α) (hK : ∀ p, MeasurableSet {v | p ∈ K v})
    (G : Set Ω) :
    ∫ u in G, (#(K u) : ℝ) ∂μ = ∑ p, μ.real (G ∩ {v | p ∈ K v}) := by
  simp_rw [card_eq_sum_indicator K]
  rw [integral_finsetSum _ fun p _ => (integrable_const 1).indicator (hK p)]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_indicator (hK p), Measure.restrict_restrict (hK p), setIntegral_const,
    smul_eq_mul, mul_one, Set.inter_comm]

/-- `|u i| ≤ q` and `|u i|` is the strict minimum of `|u|` over the window `W` (used for `i ∈ W`). -/
def recSet (q : ℝ) (W : Finset (Fin (n + 1))) (i : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) :=
  {u | |u i| ≤ q ∧ ∀ l ∈ W, l ≠ i → |u i| < |u l|}

lemma measurableSet_recSet (q : ℝ) (W : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    MeasurableSet (recSet q W i) := by
  have habs : ∀ l : Fin (n + 1), Measurable fun u : Fin (n + 1) → ℝ => |u l| :=
    fun l => continuous_abs.measurable.comp (measurable_pi_apply l)
  have h2 : {u : Fin (n + 1) → ℝ | ∀ l ∈ W, l ≠ i → |u i| < |u l|}
      = ⋂ l ∈ W, ⋂ (_ : l ≠ i), {u | |u i| < |u l|} := by
    ext u; simp
  show MeasurableSet ({u : Fin (n + 1) → ℝ | |u i| ≤ q} ∩ {u | ∀ l ∈ W, l ≠ i → |u i| < |u l|})
  rw [h2]
  exact (measurableSet_le (habs i) measurable_const).inter
    (W.measurableSet_biInter fun l _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (habs i) (habs l))

lemma abs_flip (u : Fin (n + 1) → ℝ) (j l : Fin (n + 1)) :
    |Function.update u j (-u j) l| = |u l| := by
  by_cases h : l = j
  · subst h; simp
  · simp [h]

lemma flip_mem_recSet (q : ℝ) (W : Finset (Fin (n + 1))) (i j : Fin (n + 1))
    (u : Fin (n + 1) → ℝ) : Function.update u j (-u j) ∈ recSet q W i ↔ u ∈ recSet q W i := by
  simp only [recSet, Set.mem_ofPred_eq, abs_flip]

lemma measurePreserving_comp_perm (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (σ : Equiv.Perm (Fin (n + 1))) :
    MeasurePreserving (fun u : Fin (n + 1) → ℝ => u ∘ σ)
      (Measure.pi fun _ : Fin (n + 1) => ν) (Measure.pi fun _ : Fin (n + 1) => ν) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin (n + 1) => ℝ) (fun _ => ν) σ.symm
  convert h using 1
  funext u
  funext i
  have := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ : Fin (n + 1) => ℝ) u (σ i)
  simpa using this.symm

lemma measurePreserving_flip (ν : Measure ℝ) [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (j : Fin (n + 1)) :
    MeasurePreserving (fun u : Fin (n + 1) → ℝ => Function.update u j (-u j))
      (Measure.pi fun _ : Fin (n + 1) => ν) (Measure.pi fun _ : Fin (n + 1) => ν) := by
  have h := measurePreserving_pi (fun _ : Fin (n + 1) => ν) (fun _ : Fin (n + 1) => ν)
    (f := fun l => if l = j then (Neg.neg : ℝ → ℝ) else id)
    (fun l => by
      split_ifs
      · exact Measure.measurePreserving_neg ν
      · exact MeasurePreserving.id ν)
  convert h using 1
  funext u
  funext l
  by_cases hl : l = j
  · subst hl; simp
  · simp [hl]

section

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] {q ε : ℝ} (G : Set (Fin (n + 1) → ℝ))

lemma perm_mem_iff (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))), ∀ u ∈ G, u ∘ σ ∈ G)
    (σ : Equiv.Perm (Fin (n + 1))) (u : Fin (n + 1) → ℝ) : u ∘ σ ∈ G ↔ u ∈ G := by
  refine ⟨fun h => ?_, hperm σ u⟩
  have := hperm σ⁻¹ _ h
  have e : (u ∘ σ) ∘ (σ⁻¹ : Equiv.Perm (Fin (n + 1))) = u := by
    funext l; simp
  rwa [e] at this

lemma flip_mem_iff (hflip : ∀ j, ∀ u ∈ G, Function.update u j (-u j) ∈ G)
    (j : Fin (n + 1)) (u : Fin (n + 1) → ℝ) : Function.update u j (-u j) ∈ G ↔ u ∈ G := by
  refine ⟨fun h => ?_, hflip j u⟩
  have := hflip j _ h
  have e : Function.update (Function.update u j (-u j)) j (-(Function.update u j (-u j)) j) = u := by
    funext l
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl]
  rwa [e] at this

lemma measureReal_recSet_swap (hG : MeasurableSet G)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))), ∀ u ∈ G, u ∘ σ ∈ G)
    (W : Finset (Fin (n + 1))) {i j : Fin (n + 1)} (hi : i ∈ W) (hj : j ∈ W) :
    (Measure.pi fun _ : Fin (n + 1) => ν).real (G ∩ recSet q W i)
      = (Measure.pi fun _ : Fin (n + 1) => ν).real (G ∩ recSet q W j) := by
  have hσW : ∀ l ∈ W, Equiv.swap i j l ∈ W := by
    intro l hl
    by_cases h1 : l = i
    · rw [h1, Equiv.swap_apply_left]; exact hj
    by_cases h2 : l = j
    · rw [h2, Equiv.swap_apply_right]; exact hi
    · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hpre : (fun u : Fin (n + 1) → ℝ => u ∘ Equiv.swap i j) ⁻¹' (G ∩ recSet q W j)
      = G ∩ recSet q W i := by
    ext u
    simp only [Set.mem_preimage, Set.mem_inter_iff, perm_mem_iff G hperm]
    refine and_congr_right fun _ => ?_
    simp only [recSet, Set.mem_ofPred_eq, Function.comp_apply, Equiv.swap_apply_right]
    refine and_congr_right fun _ => ⟨fun h l hl hne => ?_, fun h l hl hne => ?_⟩
    · have := h (Equiv.swap i j l) (hσW l hl) (fun e => hne ((Equiv.swap i j).injective
        (by rw [e, Equiv.swap_apply_left])))
      rwa [Equiv.swap_apply_self] at this
    · exact h _ (hσW l hl) (fun e => hne ((Equiv.swap i j).injective
        (by rw [e, Equiv.swap_apply_right])))
  rw [← hpre]
  exact (measurePreserving_comp_perm ν (Equiv.swap i j)).measureReal_preimage
    (hG.inter (measurableSet_recSet q W j)).nullMeasurableSet

lemma measureReal_all_gt (hq : ν.real {x | |x| ≤ q} = q) (W : Finset (Fin (n + 1))) :
    (Measure.pi fun _ : Fin (n + 1) => ν).real {u | ∃ l ∈ W, |u l| ≤ q}ᶜ = (1 - q) ^ #W := by
  classical
  have hC : MeasurableSet {x : ℝ | |x| ≤ q} := measurableSet_le continuous_abs.measurable measurable_const
  have hset : {u : Fin (n + 1) → ℝ | ∃ l ∈ W, |u l| ≤ q}ᶜ
      = Set.pi Set.univ fun l => if l ∈ W then {x : ℝ | |x| ≤ q}ᶜ else Set.univ := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Set.mem_pi, Set.mem_univ,
      true_imp_iff]
    refine forall_congr' fun l => ?_
    by_cases hl : l ∈ W <;> simp [hl]
  have hν : ν.real {x : ℝ | |x| ≤ q}ᶜ = 1 - q := by
    rw [measureReal_compl hC, hq]; simp
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have : ∀ l : Fin (n + 1), (ν (if l ∈ W then {x : ℝ | |x| ≤ q}ᶜ else Set.univ)).toReal
      = if l ∈ W then (1 - q) else 1 := by
    intro l
    by_cases hl : l ∈ W
    · simp only [hl, ite_true]; exact hν
    · simp [hl]
  simp_rw [this]
  rw [Fintype.prod_ite_mem, prod_const]

/-- The record probability in a window is at least `(1 - (1 - q) ^ s - ε) / s`. -/
lemma le_card_mul_measureReal_recSet (hq : ν.real {x | |x| ≤ q} = q) (hG : MeasurableSet G)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))), ∀ u ∈ G, u ∘ σ ∈ G)
    (hinj : ∀ u ∈ G, ∀ i l, i ≠ l → |u i| ≠ |u l|)
    (hε : (Measure.pi fun _ : Fin (n + 1) => ν).real Gᶜ ≤ ε)
    (W : Finset (Fin (n + 1))) {j : Fin (n + 1)} (hj : j ∈ W) :
    1 - (1 - q) ^ #W - ε
      ≤ (#W : ℝ) * (Measure.pi fun _ : Fin (n + 1) => ν).real (G ∩ recSet q W j) := by
  have hsum : (#W : ℝ) * (Measure.pi fun _ : Fin (n + 1) => ν).real (G ∩ recSet q W j)
      = ∑ i ∈ W, (Measure.pi fun _ : Fin (n + 1) => ν).real (G ∩ recSet q W i) := by
    rw [sum_congr rfl fun i hi => measureReal_recSet_swap ν G hG hperm W hi hj, sum_const,
      nsmul_eq_mul]
  have hdisj : Set.PairwiseDisjoint (↑W) fun i => G ∩ recSet q W i := by
    intro i hi i' hi' hne
    refine Set.disjoint_left.2 ?_
    rintro u ⟨_, h1⟩ ⟨_, h2⟩
    exact lt_asymm (h1.2 i' hi' hne.symm) (h2.2 i hi hne)
  have hU := measureReal_biUnion_finset (μ := Measure.pi fun _ : Fin (n + 1) => ν) hdisj
    (fun i _ => hG.inter (measurableSet_recSet q W i))
  have hsub : G ∩ {u | ∃ l ∈ W, |u l| ≤ q} ⊆ ⋃ i ∈ W, G ∩ recSet q W i := by
    rintro u ⟨hu, l, hl, hlq⟩
    obtain ⟨i, hi, hmin⟩ := W.exists_min_image (fun l => |u l|) ⟨l, hl⟩
    exact Set.mem_iUnion₂.2 ⟨i, hi, hu, (hmin l hl).trans hlq, fun l' hl' hne =>
      lt_of_le_of_ne (hmin l' hl') (hinj u hu i l' hne.symm)⟩
  have h1 := measureReal_mono (μ := Measure.pi fun _ : Fin (n + 1) => ν) hsub (measure_ne_top _ _)
  have hcov : (Set.univ : Set (Fin (n + 1) → ℝ))
      ⊆ (G ∩ {u | ∃ l ∈ W, |u l| ≤ q}) ∪ Gᶜ ∪ {u | ∃ l ∈ W, |u l| ≤ q}ᶜ := by
    intro u _
    by_cases h : u ∈ G
    · by_cases h' : u ∈ {u : Fin (n + 1) → ℝ | ∃ l ∈ W, |u l| ≤ q}
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inr h'
    · exact Or.inl (Or.inr h)
  have h2 := measureReal_mono (μ := Measure.pi fun _ : Fin (n + 1) => ν) hcov (measure_ne_top _ _)
  have h3 := measureReal_union_le (μ := Measure.pi fun _ : Fin (n + 1) => ν)
    ((G ∩ {u | ∃ l ∈ W, |u l| ≤ q}) ∪ Gᶜ) {u | ∃ l ∈ W, |u l| ≤ q}ᶜ
  have h4 := measureReal_union_le (μ := Measure.pi fun _ : Fin (n + 1) => ν)
    (G ∩ {u | ∃ l ∈ W, |u l| ≤ q}) Gᶜ
  rw [measureReal_all_gt ν hq W] at h3
  rw [probReal_univ] at h2
  rw [hsum, ← hU]
  linarith

/-- Sum of the record probabilities. -/
lemma le_integral_card (hq0 : 0 < q) (hq1 : q ≤ 1) (hq : ν.real {x | |x| ≤ q} = q)
    (hG : MeasurableSet G)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))), ∀ u ∈ G, u ∘ σ ∈ G)
    (hinj : ∀ u ∈ G, ∀ i l, i ≠ l → |u i| ≠ |u l|)
    (hε : (Measure.pi fun _ : Fin (n + 1) => ν).real Gᶜ ≤ ε)
    (S : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1))) (W : Fin (n + 1) → Finset (Fin (n + 1)))
    (hW : ∀ j, j ∈ W j) (hS : ∀ j u, j ∈ S u ↔ u ∈ recSet q (W j) j)
    (e : Equiv.Perm (Fin (n + 1))) (hcard : ∀ j, #(W j) = (e j : ℕ) + 1) :
    (1 - ε) * ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) + Real.log q
      ≤ ∫ u in G, (#(S u) : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => ν) := by
  have hSset : ∀ j, {v | j ∈ S v} = recSet q (W j) j := fun j => Set.ext fun u => hS j u
  rw [setIntegral_card _ S (fun j => by rw [hSset]; exact measurableSet_recSet q _ j)]
  simp_rw [hSset]
  set f : ℕ → ℝ := fun s => (1 - (1 - q) ^ (s + 1) - ε) / ((s : ℝ) + 1) with hf
  have hterm : ∀ j : Fin (n + 1), f (e j)
      ≤ (Measure.pi fun _ : Fin (n + 1) => ν).real (G ∩ recSet q (W j) j) := by
    intro j
    have h := le_card_mul_measureReal_recSet ν G hq hG hperm hinj hε (W j) (hW j)
    rw [hcard j] at h
    push_cast at h
    rw [hf]
    simp only
    rw [div_le_iff₀' (by positivity)]
    exact h
  have h1 : ∑ j : Fin (n + 1), f (e j) = ∑ s ∈ range (n + 1), f s := by
    rw [Equiv.sum_comp e (fun j : Fin (n + 1) => f j), Fin.sum_univ_eq_sum_range]
  have h2 : ∑ s ∈ range (n + 1), f s = (1 - ε) * ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1)
      - ∑ s ∈ range (n + 1), (1 - q) ^ (s + 1) / ((s : ℝ) + 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [hf]; ring
  have h3 : ∑ s ∈ range (n + 1), (1 - q) ^ (s + 1) / ((s : ℝ) + 1) ≤ -Real.log q := by
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - q)
      (by rw [abs_lt]; constructor <;> linarith)
    rw [sub_sub_cancel] at hs
    exact sum_le_hasSum _ (fun s _ => by
      have : 0 ≤ 1 - q := by linarith
      positivity) hs
  calc (1 - ε) * ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) + Real.log q
      ≤ ∑ s ∈ range (n + 1), f s := by rw [h2]; linarith
    _ = ∑ j : Fin (n + 1), f (e j) := h1.symm
    _ ≤ _ := sum_le_sum fun j _ => hterm j

variable [ν.IsNegInvariant] (φ : ℝ → ℝ)

lemma measurableSet_mem_nbrs (S : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1)))
    (hSm : ∀ j, MeasurableSet {u | j ∈ S u}) (p : Fin (n + 1) × Fin (n + 1)) :
    MeasurableSet {u | p ∈ nbrs (S u)} := by
  have h : ∀ j, Measurable fun v => j ∈ S v := fun j => measurableSet_setOfPred.1 (hSm j)
  simp only [nbrs, mem_filter, mem_product]
  exact measurableSet_setOfPred.2 (((h _).and (h _)).and
    (measurable_const.and (Measurable.forall fun m => (h m).imp measurable_const)))

lemma measurableSet_mem_signFilter (hφ : Measurable φ)
    (S : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1)))
    (hSm : ∀ j, MeasurableSet {u | j ∈ S u}) (c : Fin (n + 1) → ℝ)
    (w : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (hw : ∀ u l, w u l = c l * φ (u l))
    (p : Fin (n + 1) × Fin (n + 1)) :
    MeasurableSet {u | p ∈ nbrs (S u) ∧ w u p.1 * w u p.2 < 0} := by
  have hm : ∀ l, Measurable fun u : Fin (n + 1) → ℝ => w u l := by
    intro l
    simp_rw [hw]
    exact measurable_const.mul (hφ.comp (measurable_pi_apply l))
  exact (measurableSet_mem_nbrs S hSm p).inter
    (measurableSet_lt ((hm p.1).mul (hm p.2)) measurable_const)

/-- Sign flip: on `G`, half of the neighbouring pairs are sign changes on average. -/
lemma two_mul_measureReal_signFilter (hφ : Measurable φ) (hodd : ∀ x, φ (-x) = -φ x)
    (hG : MeasurableSet G)
    (hflip : ∀ j, ∀ u ∈ G, Function.update u j (-u j) ∈ G)
    (hne : ∀ u ∈ G, ∀ l, φ (u l) ≠ 0)
    (S : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1)))
    (hSm : ∀ j, MeasurableSet {u | j ∈ S u})
    (hSf : ∀ j u, S (Function.update u j (-u j)) = S u)
    (c : Fin (n + 1) → ℝ) (hc : ∀ l, c l ≠ 0)
    (w : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (hw : ∀ u l, w u l = c l * φ (u l))
    (p : Fin (n + 1) × Fin (n + 1)) :
    2 * (Measure.pi fun _ : Fin (n + 1) => ν).real
        (G ∩ {u | p ∈ nbrs (S u) ∧ w u p.1 * w u p.2 < 0})
      = (Measure.pi fun _ : Fin (n + 1) => ν).real (G ∩ {u | p ∈ nbrs (S u)}) := by
  by_cases hp : p.1 < p.2
  swap
  · have e1 : ∀ u, p ∉ nbrs (S u) := fun u h => hp (by
      simp only [nbrs, mem_filter] at h; exact h.2.1)
    simp [e1]
  have hm : ∀ l, Measurable fun u : Fin (n + 1) → ℝ => w u l := by
    intro l
    simp_rw [hw]
    exact measurable_const.mul (hφ.comp (measurable_pi_apply l))
  set N : Set (Fin (n + 1) → ℝ) := {u | p ∈ nbrs (S u)} with hN
  set Ng : Set (Fin (n + 1) → ℝ) := {u | w u p.1 * w u p.2 < 0} with hNg
  set Ps : Set (Fin (n + 1) → ℝ) := {u | 0 < w u p.1 * w u p.2} with hPs
  have hNm : MeasurableSet N := measurableSet_mem_nbrs S hSm p
  have hNgm : MeasurableSet Ng := measurableSet_lt ((hm p.1).mul (hm p.2)) measurable_const
  have hPsm : MeasurableSet Ps := measurableSet_lt measurable_const ((hm p.1).mul (hm p.2))
  have hfil : {u | p ∈ nbrs (S u) ∧ w u p.1 * w u p.2 < 0} = N ∩ Ng := rfl
  rw [hfil]
  have hpre : (fun u : Fin (n + 1) → ℝ => Function.update u p.2 (-u p.2)) ⁻¹' (G ∩ (N ∩ Ng))
      = G ∩ (N ∩ Ps) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_inter_iff, flip_mem_iff G hflip, hN, hNg, hPs,
      Set.mem_ofPred_eq, hSf]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [hw, hw, hw, hw, Function.update_of_ne hp.ne, Function.update_self, hodd]
    constructor <;> intro h <;> nlinarith
  have hsplit : G ∩ N = (G ∩ (N ∩ Ng)) ∪ (G ∩ (N ∩ Ps)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_union, hNg, hPs, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hn⟩
      have h0 : w u p.1 * w u p.2 ≠ 0 := by
        rw [hw, hw]
        exact mul_ne_zero (mul_ne_zero (hc _) (hne u hu _)) (mul_ne_zero (hc _) (hne u hu _))
      rcases lt_or_gt_of_ne h0 with h | h
      · exact Or.inl ⟨hu, hn, h⟩
      · exact Or.inr ⟨hu, hn, h⟩
    · rintro (⟨hu, hn, _⟩ | ⟨hu, hn, _⟩) <;> exact ⟨hu, hn⟩
  have hdisj : Disjoint (G ∩ (N ∩ Ng)) (G ∩ (N ∩ Ps)) := by
    refine Set.disjoint_left.2 ?_
    rintro u ⟨_, _, h1⟩ ⟨_, _, h2⟩
    exact lt_asymm (a := w u p.1 * w u p.2) (b := 0) h1 h2
  have heq := (measurePreserving_flip ν p.2).measureReal_preimage
    (hG.inter (hNm.inter hNgm)).nullMeasurableSet
  rw [hpre] at heq
  rw [hsplit, measureReal_union hdisj (hG.inter (hNm.inter hPsm)), heq]
  ring

lemma two_mul_integral_signChanges (hφ : Measurable φ) (hodd : ∀ x, φ (-x) = -φ x)
    (hG : MeasurableSet G)
    (hflip : ∀ j, ∀ u ∈ G, Function.update u j (-u j) ∈ G)
    (hne : ∀ u ∈ G, ∀ l, φ (u l) ≠ 0)
    (S : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1)))
    (hSm : ∀ j, MeasurableSet {u | j ∈ S u})
    (hSf : ∀ j u, S (Function.update u j (-u j)) = S u)
    (c : Fin (n + 1) → ℝ) (hc : ∀ l, c l ≠ 0)
    (w : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (hw : ∀ u l, w u l = c l * φ (u l)) :
    2 * ∫ u in G, (signChanges (S u) (w u) : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => ν)
      = ∫ u in G, (#(nbrs (S u)) : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => ν) := by
  simp only [signChanges]
  rw [setIntegral_card _ _ (fun p => by
      simp only [mem_filter]
      exact measurableSet_mem_signFilter φ hφ S hSm c w hw p),
    setIntegral_card _ (fun u => nbrs (S u)) (measurableSet_mem_nbrs S hSm), mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [mem_filter]
  exact two_mul_measureReal_signFilter ν G φ hφ hodd hG hflip hne S hSm hSf c hc w hw p

omit [ν.IsNegInvariant] in
lemma integrable_signChanges (hφ : Measurable φ)
    (S : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1)))
    (hSm : ∀ j, MeasurableSet {u | j ∈ S u}) (c : Fin (n + 1) → ℝ)
    (w : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (hw : ∀ u l, w u l = c l * φ (u l)) :
    Integrable (fun u => (signChanges (S u) (w u) : ℝ))
      ((Measure.pi fun _ : Fin (n + 1) => ν).restrict G) := by
  simp only [signChanges]
  refine integrable_card _ _ (fun p => ?_)
  simp only [mem_filter]
  exact measurableSet_mem_signFilter φ hφ S hSm c w hw p

/-- One side (suffix or prefix records) of Lemma 2. -/
lemma side_bound (hφ : Measurable φ) (hodd : ∀ x, φ (-x) = -φ x)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hq : ν.real {x | |x| ≤ q} = q)
    (hG : MeasurableSet G)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))), ∀ u ∈ G, u ∘ σ ∈ G)
    (hflip : ∀ j, ∀ u ∈ G, Function.update u j (-u j) ∈ G)
    (hinj : ∀ u ∈ G, ∀ i l, i ≠ l → |u i| ≠ |u l|)
    (hne : ∀ u ∈ G, ∀ l, φ (u l) ≠ 0)
    (hε : (Measure.pi fun _ : Fin (n + 1) => ν).real Gᶜ ≤ ε)
    (S : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1))) (W : Fin (n + 1) → Finset (Fin (n + 1)))
    (hW : ∀ j, j ∈ W j) (hS : ∀ j u, j ∈ S u ↔ u ∈ recSet q (W j) j)
    (e : Equiv.Perm (Fin (n + 1))) (hcard : ∀ j, #(W j) = (e j : ℕ) + 1) :
    (1 - ε) * ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) + Real.log q - 1
      ≤ ∫ u in G, (signChanges (S u) (φ ∘ u) : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => ν)
        + ∫ u in G, (signChanges (S u) (alt (φ ∘ u)) : ℝ)
          ∂(Measure.pi fun _ : Fin (n + 1) => ν) := by
  have hSset : ∀ j, {v | j ∈ S v} = recSet q (W j) j := fun j => Set.ext fun u => hS j u
  have hSm : ∀ j, MeasurableSet {u | j ∈ S u} := fun j => by
    rw [hSset]; exact measurableSet_recSet q _ j
  have hSf : ∀ j u, S (Function.update u j (-u j)) = S u := by
    intro j u
    ext i
    rw [hS, hS, flip_mem_recSet]
  have hA := two_mul_integral_signChanges ν G φ hφ hodd hG hflip hne S hSm hSf
    (fun _ => 1) (fun _ => one_ne_zero) (fun u => φ ∘ u) (fun u l => by simp)
  have hB := two_mul_integral_signChanges ν G φ hφ hodd hG hflip hne S hSm hSf
    (fun l => (-1) ^ (l : ℕ)) (fun l => pow_ne_zero _ (by norm_num))
    (fun u => alt (φ ∘ u)) (fun u l => by simp [alt])
  have hC := le_integral_card ν G hq0 hq1 hq hG hperm hinj hε S W hW hS e hcard
  have hSint := integrable_card ((Measure.pi fun _ : Fin (n + 1) => ν).restrict G) S hSm
  have hNint := integrable_card ((Measure.pi fun _ : Fin (n + 1) => ν).restrict G)
    (fun u => nbrs (S u)) (measurableSet_mem_nbrs S hSm)
  have hmono : ∫ u in G, (#(S u) : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => ν)
      ≤ ∫ u in G, ((#(nbrs (S u)) : ℝ) + 1) ∂(Measure.pi fun _ : Fin (n + 1) => ν) :=
    integral_mono hSint (hNint.add (integrable_const 1))
      (fun u => by exact_mod_cast card_le_card_nbrs_add_one (S u))
  rw [integral_add hNint (integrable_const 1), setIntegral_const, smul_eq_mul, mul_one] at hmono
  have hG1 : (Measure.pi fun _ : Fin (n + 1) => ν).real G ≤ 1 := measureReal_le_one
  linarith

end

/-- **Lemma 2.** `ν` is symmetric with `ν {|x| ≤ q} = q`, and `G` is an event, invariant under
permutations of the coordinates and under changing the sign of one coordinate, of probability at
least `1 - ε`, on which the `|u l|` are distinct. -/
theorem le_integral_signChanges (ν : Measure ℝ) [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hodd : ∀ x, φ (-x) = -φ x)
    {q ε : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hq : ν.real {x | |x| ≤ q} = q)
    (G : Set (Fin (n + 1) → ℝ)) (hG : MeasurableSet G)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))), ∀ u ∈ G, u ∘ σ ∈ G)
    (hflip : ∀ j, ∀ u ∈ G, Function.update u j (-u j) ∈ G)
    (hinj : ∀ u ∈ G, ∀ i l, i ≠ l → |u i| ≠ |u l|)
    (hne : ∀ u ∈ G, ∀ l, φ (u l) ≠ 0)
    (hε : (Measure.pi fun _ : Fin (n + 1) => ν).real Gᶜ ≤ ε) :
    2 * ((1 - ε) * ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) + Real.log q - 1)
      ≤ ∫ u in G, ((signChanges (suf q u) (φ ∘ u) + signChanges (suf q u) (alt (φ ∘ u))
          + signChanges (pre q u) (φ ∘ u) + signChanges (pre q u) (alt (φ ∘ u)) : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin (n + 1) => ν) := by
  have hsufS : ∀ (j : Fin (n + 1)) (u : Fin (n + 1) → ℝ),
      j ∈ suf q u ↔ u ∈ recSet q (Ici j) j := by
    intro j u
    simp only [suf, recSet, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_Ici]
    exact and_congr_right fun _ => ⟨fun h l hl hne => h l (lt_of_le_of_ne hl (Ne.symm hne)),
      fun h l hl => h l hl.le hl.ne'⟩
  have hpreS : ∀ (j : Fin (n + 1)) (u : Fin (n + 1) → ℝ),
      j ∈ pre q u ↔ u ∈ recSet q (Iic j) j := by
    intro j u
    simp only [pre, recSet, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_Iic]
    exact and_congr_right fun _ => ⟨fun h l hl hne => h l (lt_of_le_of_ne hl hne),
      fun h l hl => h l hl.le hl.ne⟩
  have h1 := side_bound ν G φ hφ hodd hq0 hq1 hq hG hperm hflip hinj hne hε (suf q)
    (fun j => Ici j) (fun j => by simp) hsufS Fin.revPerm (fun j => by
      rw [Fin.card_Ici, Fin.revPerm_apply, Fin.val_rev]; omega)
  have h2 := side_bound ν G φ hφ hodd hq0 hq1 hq hG hperm hflip hinj hne hε (pre q)
    (fun j => Iic j) (fun j => by simp) hpreS (Equiv.refl _) (fun j => by
      rw [Fin.card_Iic]; rfl)
  have msuf : ∀ j, MeasurableSet {u : Fin (n + 1) → ℝ | j ∈ suf q u} := fun j => by
    have e : {u : Fin (n + 1) → ℝ | j ∈ suf q u} = recSet q (Ici j) j :=
      Set.ext fun u => hsufS j u
    rw [e]; exact measurableSet_recSet q _ j
  have mpre : ∀ j, MeasurableSet {u : Fin (n + 1) → ℝ | j ∈ pre q u} := fun j => by
    have e : {u : Fin (n + 1) → ℝ | j ∈ pre q u} = recSet q (Iic j) j :=
      Set.ext fun u => hpreS j u
    rw [e]; exact measurableSet_recSet q _ j
  have ia := integrable_signChanges ν G φ hφ (suf q) msuf (fun _ => 1) (fun u => φ ∘ u)
    (fun u l => by simp)
  have ib := integrable_signChanges ν G φ hφ (suf q) msuf (fun l => (-1) ^ (l : ℕ))
    (fun u => alt (φ ∘ u)) (fun u l => by simp [alt])
  have ic := integrable_signChanges ν G φ hφ (pre q) mpre (fun _ => 1) (fun u => φ ∘ u)
    (fun u l => by simp)
  have id' := integrable_signChanges ν G φ hφ (pre q) mpre (fun l => (-1) ^ (l : ℕ))
    (fun u => alt (φ ∘ u)) (fun u l => by simp [alt])
  simp only [Nat.cast_add]
  have iab : Integrable (fun u => (signChanges (suf q u) (φ ∘ u) : ℝ)
      + (signChanges (suf q u) (alt (φ ∘ u)) : ℝ))
      ((Measure.pi fun _ : Fin (n + 1) => ν).restrict G) := ia.add ib
  have iabc : Integrable (fun u => (signChanges (suf q u) (φ ∘ u) : ℝ)
      + (signChanges (suf q u) (alt (φ ∘ u)) : ℝ) + (signChanges (pre q u) (φ ∘ u) : ℝ))
      ((Measure.pi fun _ : Fin (n + 1) => ν).restrict G) := iab.add ic
  rw [integral_add iabc id', integral_add iab ic, integral_add ia ib]
  linarith

end Shepp
