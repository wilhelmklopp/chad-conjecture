import Shepp.Hull.Geometry

/-!
# Counting edges by their ends

`meanPos μ n R` is the mean number of rising edges `(i, j)` with the property `R i j`. Different
rising edges have different left ends and different right ends, and both ends are records.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace Shepp.Hull

variable {n : ℕ}

/-- The probability of a rising edge with property `R i j y`, summed over `i, j`. -/
noncomputable def meanPos (μ : Measure ℝ) (n : ℕ)
    (R : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → Prop) : ℝ≥0∞ :=
  ∑ i, ∑ j, (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y i j ∧ y i < y j ∧ R i j y}

/-- The tail of `μ`. -/
noncomputable def T (μ : Measure ℝ) (w : ℝ) : ℝ := μ.real (Set.Ioi w)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma T_nonneg (w : ℝ) : 0 ≤ T μ w := measureReal_nonneg

lemma T_le_one (w : ℝ) : T μ w ≤ 1 := measureReal_le_one

lemma T_antitone : Antitone (T μ) := fun _ _ h => measureReal_mono (Set.Ioi_subset_Ioi h)

lemma ofReal_T (w : ℝ) : ENNReal.ofReal (T μ w) = μ (Set.Ioi w) :=
  ofReal_measureReal (measure_ne_top _ _)

lemma measure_Iic (w : ℝ) : μ (Set.Iic w) = ENNReal.ofReal (1 - T μ w) := by
  rw [T, ← probReal_compl_eq_one_sub measurableSet_Ioi, Set.compl_Ioi,
    ofReal_measureReal (measure_ne_top _ _)]

lemma sum_measure_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Finset ι)
    {E : ι → Set Ω} (hE : ∀ i ∈ s, MeasurableSet (E i))
    (hd : (s : Set ι).PairwiseDisjoint E) {A : Set Ω} (hA : ∀ i ∈ s, E i ⊆ A) :
    ∑ i ∈ s, P (E i) ≤ P A := by
  rw [← measure_biUnion_finset hd hE]
  exact measure_mono (Set.iUnion₂_subset hA)

/-- Rising edges with a given left end. -/
lemma sum_right_le {R : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → Prop} (i : Fin (n + 1))
    {A : Set (Fin (n + 1) → ℝ)} (hA : MeasurableSet A)
    (h : ∀ j y, IsEdge y i j → y i < y j → R i j y → y ∈ A) :
    ∑ j, (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y i j ∧ y i < y j ∧ R i j y}
      ≤ (Measure.pi fun _ : Fin (n + 1) => μ) A := by
  have hsub : ∀ j, {y | IsEdge y i j ∧ y i < y j ∧ R i j y} ⊆ {y | IsEdge y i j ∧ y i < y j} ∩ A :=
    fun j y hy => ⟨⟨hy.1, hy.2.1⟩, h j y hy.1 hy.2.1 hy.2.2⟩
  refine (sum_le_sum fun j _ => measure_mono (hsub j)).trans ?_
  refine sum_measure_le _ _ (fun j _ => (measurableSet_rise i j).inter hA) ?_
    fun j _ => Set.inter_subset_right
  intro j _ j' _ hne
  exact Set.disjoint_left.2 fun y h1 h2 => hne (edge_right_unique h1.1.1 h2.1.1)

/-- Rising edges with a given right end. -/
lemma sum_left_le {R : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → Prop} (j : Fin (n + 1))
    {A : Set (Fin (n + 1) → ℝ)} (hA : MeasurableSet A)
    (h : ∀ i y, IsEdge y i j → y i < y j → R i j y → y ∈ A) :
    ∑ i, (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y i j ∧ y i < y j ∧ R i j y}
      ≤ (Measure.pi fun _ : Fin (n + 1) => μ) A := by
  have hsub : ∀ i, {y | IsEdge y i j ∧ y i < y j ∧ R i j y} ⊆ {y | IsEdge y i j ∧ y i < y j} ∩ A :=
    fun i y hy => ⟨⟨hy.1, hy.2.1⟩, h i y hy.1 hy.2.1 hy.2.2⟩
  refine (sum_le_sum fun i _ => measure_mono (hsub i)).trans ?_
  refine sum_measure_le _ _ (fun i _ => (measurableSet_rise i j).inter hA) ?_
    fun i _ => Set.inter_subset_right
  intro i _ i' _ hne
  exact Set.disjoint_left.2 fun y h1 h2 => hne (edge_left_unique h1.1.1 h2.1.1)

lemma pi_box (W : Finset (Fin (n + 1))) (S : Set ℝ) :
    (Measure.pi fun _ : Fin (n + 1) => μ) {y | ∀ l ∈ W, y l ∈ S} = μ S ^ #W := by
  classical
  have e : {y : Fin (n + 1) → ℝ | ∀ l ∈ W, y l ∈ S}
      = Set.pi Set.univ fun l => if l ∈ W then S else Set.univ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff]
    refine forall_congr' fun l => ?_
    by_cases hl : l ∈ W <;> simp [hl]
  rw [e, Measure.pi_pi]
  have e2 : ∀ l, μ (if l ∈ W then S else Set.univ) = if l ∈ W then μ S else 1 := by
    intro l; split_ifs <;> simp
  simp_rw [e2]
  rw [prod_ite_mem, univ_inter, prod_const]

lemma measurableSet_box (W : Finset (Fin (n + 1))) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet {y : Fin (n + 1) → ℝ | ∀ l ∈ W, y l ∈ S} := by
  have e : {y : Fin (n + 1) → ℝ | ∀ l ∈ W, y l ∈ S} = ⋂ l ∈ W, (fun y => y l) ⁻¹' S := by
    ext y; simp
  rw [e]
  exact MeasurableSet.biInter W.countable_toSet fun l _ => measurable_pi_apply l hS

/-- At most one rising edge starts at the first point. -/
theorem meanPos_zero : meanPos μ n (fun i _ _ => i = 0) ≤ 1 := by
  unfold meanPos
  rw [sum_eq_single 0]
  · exact (sum_right_le μ (R := fun i _ _ => i = 0) 0 MeasurableSet.univ
      fun _ _ _ _ _ => Set.mem_univ _).trans prob_le_one
  · intro i _ hi
    refine sum_eq_zero fun j _ => ?_
    simp [hi]
  · simp

/-- Rising edges that start at a height of at most `u`. -/
theorem meanPos_low {u : ℝ} (hu : 0 < T μ u) :
    meanPos μ n (fun i _ y => y i ≤ u) ≤ ENNReal.ofReal (1 / T μ u) := by
  have h1 := T_le_one μ u
  have hq : 0 ≤ 1 - T μ u := by linarith
  have key : ∀ i : Fin (n + 1),
      ∑ j, (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y i j ∧ y i < y j ∧ y i ≤ u}
        ≤ ENNReal.ofReal ((1 - T μ u) ^ (i : ℕ)) := by
    intro i
    refine (sum_right_le μ (R := fun i _ y => y i ≤ u) i
      (measurableSet_box (Iio i) (measurableSet_Iic (a := u))) ?_).trans ?_
    · intro j y h hp hy l hl
      exact ((edge_record h hp).2 l (mem_Iio.1 hl)).le.trans hy
    · rw [pi_box, measure_Iic, Fin.card_Iio, ENNReal.ofReal_pow hq]
  refine (sum_le_sum fun i _ => key i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => pow_nonneg hq _]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 - T μ u) ^ i) (n + 1), le_div_iff₀ hu]
  have := geom_sum_mul_neg (1 - T μ u) (n + 1)
  rw [sub_sub_cancel] at this
  rw [this]
  linarith [pow_nonneg hq (n + 1)]

theorem sum_min_le {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    ∑ s ∈ range N, min q (1 / ((s : ℝ) + 1)) ≤ 2 * Real.log (1 + N * q) := by
  have key : ∀ s : ℕ, min q (1 / ((s : ℝ) + 1))
      ≤ 2 * Real.log (1 + ((s + 1 : ℕ) : ℝ) * q) - 2 * Real.log (1 + (s : ℝ) * q) := by
    intro s
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by linarith
    push_cast
    have p1 : 0 < 1 + (s : ℝ) * q := by positivity
    have p2 : 0 < 1 + ((s : ℝ) + 1) * q := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos p2 p1)
    rw [Real.log_div p2.ne' p1.ne', inv_div] at h1
    have h2 : 1 - (1 + (s : ℝ) * q) / (1 + ((s : ℝ) + 1) * q) = q / (1 + ((s : ℝ) + 1) * q) := by
      field_simp; ring
    have h3 : min q (1 / ((s : ℝ) + 1)) ≤ 2 * (q / (1 + ((s : ℝ) + 1) * q)) := by
      rw [← mul_div_assoc, le_div_iff₀ p2]
      rcases le_total (((s : ℝ) + 1) * q) 1 with h | h
      · calc min q (1 / ((s : ℝ) + 1)) * (1 + ((s : ℝ) + 1) * q)
            ≤ q * (1 + ((s : ℝ) + 1) * q) := mul_le_mul_of_nonneg_right (min_le_left _ _) p2.le
          _ ≤ 2 * q := by nlinarith
      · calc min q (1 / ((s : ℝ) + 1)) * (1 + ((s : ℝ) + 1) * q)
            ≤ 1 / ((s : ℝ) + 1) * (1 + ((s : ℝ) + 1) * q) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) p2.le
          _ ≤ 2 * q := by
              rw [one_div, inv_mul_le_iff₀ hs1]
              nlinarith
    linarith
  refine (sum_le_sum fun s _ => key s).trans ?_
  rw [sum_range_sub (fun s : ℕ => 2 * Real.log (1 + (s : ℝ) * q))]
  simp

/-- The set of heights whose strict maximum over `l ≤ j` is at `i`. -/
def topSet (j i : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) := {y | ∀ l ≤ j, l ≠ i → y l < y i}

lemma measurableSet_topSet (j i : Fin (n + 1)) : MeasurableSet (topSet j i) := by
  have e : topSet j i = ⋂ l, ⋂ _ : l ≤ j, ⋂ _ : l ≠ i, {y : Fin (n + 1) → ℝ | y l < y i} := by
    ext y; simp [topSet]
  rw [e]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply l) (measurable_pi_apply i)

lemma measure_topSet_swap {j i : Fin (n + 1)} (hi : i ≤ j) :
    (Measure.pi fun _ : Fin (n + 1) => μ) (topSet j i)
      = (Measure.pi fun _ : Fin (n + 1) => μ) (topSet j j) := by
  have hσ : ∀ l ≤ j, Equiv.swap i j l ≤ j := by
    intro l hl
    by_cases h1 : l = i
    · rw [h1, Equiv.swap_apply_left]
    by_cases h2 : l = j
    · rw [h2, Equiv.swap_apply_right]; exact hi
    · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hpre : (fun u : Fin (n + 1) → ℝ => u ∘ Equiv.swap i j) ⁻¹' (topSet j j) = topSet j i := by
    ext u
    simp only [topSet, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply,
      Equiv.swap_apply_right]
    refine ⟨fun h l hl hne => ?_, fun h l hl hne => ?_⟩
    · have := h (Equiv.swap i j l) (hσ l hl) (fun e => hne ((Equiv.swap i j).injective
        (by rw [e, Equiv.swap_apply_left])))
      rwa [Equiv.swap_apply_self] at this
    · exact h _ (hσ l hl) (fun e => hne ((Equiv.swap i j).injective
        (by rw [e, Equiv.swap_apply_right])))
  rw [← hpre]
  exact (measurePreserving_comp_perm μ (Equiv.swap i j)).measure_preimage
    (measurableSet_topSet j j).nullMeasurableSet

lemma measure_topSet_le (j : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) => μ) (topSet j j) ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
  have h1 : ∑ i ∈ Iic j, (Measure.pi fun _ : Fin (n + 1) => μ) (topSet j i) ≤ 1 := by
    refine (sum_measure_le _ _ (fun i _ => measurableSet_topSet j i) ?_
      fun i _ => Set.subset_univ _).trans prob_le_one
    intro i hi i' hi' hne
    refine Set.disjoint_left.2 fun y h1 h2 => ?_
    exact lt_asymm (h1 i' (mem_Iic.1 (mem_coe.1 hi')) hne.symm)
      (h2 i (mem_Iic.1 (mem_coe.1 hi)) hne)
  rw [sum_congr rfl fun i hi => measure_topSet_swap μ (mem_Iic.1 hi), sum_const, Fin.card_Iic,
    nsmul_eq_mul] at h1
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [one_div, ENNReal.ofReal_inv_of_pos hj, ENNReal.le_inv_iff_mul_le, mul_comm]
  refine le_trans (le_of_eq ?_) h1
  congr 1
  rw [show ((j : ℝ) + 1) = (((j : ℕ) + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]

/-- Rising edges that end above the height `a`. -/
theorem meanPos_high (a : ℝ) :
    meanPos μ n (fun _ j y => a < y j) ≤ ENNReal.ofReal (2 * Real.log (1 + (n + 1) * T μ a)) := by
  have key : ∀ j : Fin (n + 1),
      ∑ i, (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y i j ∧ y i < y j ∧ a < y j}
        ≤ ENNReal.ofReal (min (T μ a) (1 / ((j : ℝ) + 1))) := by
    intro j
    rw [ENNReal.ofReal_min]
    refine le_min ?_ ?_
    · refine (sum_left_le μ (R := fun _ j y => a < y j) j
        (measurable_pi_apply j (measurableSet_Ioi (a := a))) fun i y _ _ h => h).trans ?_
      have := pi_box μ {j} (Set.Ioi a)
      simp only [mem_singleton, forall_eq, card_singleton, pow_one] at this
      rw [ofReal_T, ← this]
      exact le_rfl
    · refine (sum_left_le μ (R := fun _ j y => a < y j) j (measurableSet_topSet j j) ?_).trans
        (measure_topSet_le μ j)
      intro i y h hp _ l hl hne
      exact (edge_record h hp).1 l (lt_of_le_of_ne hl hne)
  unfold meanPos
  rw [sum_comm]
  refine (sum_le_sum fun j _ => key j).trans ?_
  have h0 := T_nonneg μ a
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => le_min h0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Fin.sum_univ_eq_sum_range (fun s : ℕ => min (T μ a) (1 / ((s : ℝ) + 1))) (n + 1)]
  have := sum_min_le h0 (n + 1)
  push_cast at this
  exact this

/-- Rising edges whose line stays below `b`. -/
theorem meanPos_short (b : ℝ) : meanPos μ n (fun i j y => line y i j n < b)
    ≤ ENNReal.ofReal (n * (1 - μ.real (Set.Ici b)) ^ (n + 1)) := by
  have hb : 0 ≤ 1 - μ.real (Set.Ici b) := sub_nonneg.2 measureReal_le_one
  have hI : μ (Set.Iio b) = ENNReal.ofReal (1 - μ.real (Set.Ici b)) := by
    rw [← probReal_compl_eq_one_sub measurableSet_Ici, Set.compl_Ici,
      ofReal_measureReal (measure_ne_top _ _)]
  have key : ∀ i : Fin (n + 1),
      ∑ j, (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y i j ∧ y i < y j ∧ line y i j n < b}
        ≤ ENNReal.ofReal ((1 - μ.real (Set.Ici b)) ^ (n + 1)) := by
    intro i
    refine (sum_right_le μ (R := fun i j y => line y i j n < b) i
      (measurableSet_box univ (measurableSet_Iio (a := b))) ?_).trans ?_
    · intro j y h hp hy l _
      exact (le_line_right h hp l).trans_lt hy
    · rw [pi_box, hI, card_univ, Fintype.card_fin, ENNReal.ofReal_pow hb]
  unfold meanPos
  rw [Fin.sum_univ_castSucc]
  have hlast : ∑ j, (Measure.pi fun _ : Fin (n + 1) => μ)
      {y | IsEdge y (Fin.last n) j ∧ y (Fin.last n) < y j ∧ line y (Fin.last n) j n < b} = 0 := by
    refine sum_eq_zero fun j _ => ?_
    have : {y : Fin (n + 1) → ℝ | IsEdge y (Fin.last n) j ∧ y (Fin.last n) < y j ∧
        line y (Fin.last n) j n < b} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => absurd h.1.1 (not_lt.2 (Fin.le_last j))
    rw [this, measure_empty]
  rw [hlast, add_zero]
  refine (sum_le_sum fun i _ => key i.castSucc).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-! ### All edges -/

lemma measurePreserving_rev : MeasurePreserving (fun y : Fin (n + 1) → ℝ => fun l => y (Fin.rev l))
    (Measure.pi fun _ : Fin (n + 1) => μ) (Measure.pi fun _ : Fin (n + 1) => μ) :=
  measurePreserving_comp_perm μ Fin.revPerm

lemma measure_fall (i j : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y i j ∧ y j < y i}
      = (Measure.pi fun _ : Fin (n + 1) => μ)
          {y | IsEdge y (Fin.rev j) (Fin.rev i) ∧ y (Fin.rev j) < y (Fin.rev i)} := by
  rw [← (measurePreserving_rev μ).measure_preimage (measurableSet_rise _ _).nullMeasurableSet]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, edge_rev, Fin.rev_rev]

lemma sum_flat_le : ∑ p : Fin (n + 1) × Fin (n + 1),
    (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y p.1 p.2 ∧ y p.1 = y p.2} ≤ 1 := by
  refine (sum_measure_le _ _ (fun p _ => (measurableSet_edge p.1 p.2).inter
    (measurableSet_eq_fun (measurable_pi_apply p.1) (measurable_pi_apply p.2))) ?_
      fun i _ => Set.subset_univ _).trans prob_le_one
  intro p _ p' _ hne
  refine Set.disjoint_left.2 fun y h1 h2 => hne ?_
  have := edge_flat_unique h1.1 h2.1 h1.2 h2.2
  exact Prod.ext this.1 this.2

/-- Rising edges, falling edges and at most one horizontal edge. -/
theorem expectedEdges_le (n : ℕ) :
    ENNReal.ofReal (expectedEdges μ n) ≤ 2 * meanPos μ n (fun _ _ _ => True) + 1 := by
  classical
  have e1 : expectedEdges μ n = ∑ p : Fin (n + 1) × Fin (n + 1),
      (Measure.pi fun _ : Fin (n + 1) => μ).real {y | IsEdge y p.1 p.2} := by
    have hm : ∀ p : Fin (n + 1) × Fin (n + 1),
        MeasurableSet {y : Fin (n + 1) → ℝ | IsEdge y p.1 p.2} := fun p => measurableSet_edge _ _
    have e : ∀ y : Fin (n + 1) → ℝ, (edgeCount y : ℝ) = ∑ p : Fin (n + 1) × Fin (n + 1),
        ({y | IsEdge y p.1 p.2} : Set (Fin (n + 1) → ℝ)).indicator (fun _ => (1 : ℝ)) y := by
      intro y
      simp [edgeCount, Set.indicator_apply]
    unfold expectedEdges
    simp_rw [e]
    rw [integral_finsetSum _ fun p _ => (integrable_const 1).indicator (hm p)]
    refine sum_congr rfl fun p _ => ?_
    rw [integral_indicator_const _ (hm p)]
    simp
  rw [e1, ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
  simp_rw [ofReal_measureReal (measure_ne_top _ _)]
  have h3 : ∀ p : Fin (n + 1) × Fin (n + 1),
      (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y p.1 p.2}
        ≤ (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y p.1 p.2 ∧ y p.1 < y p.2}
          + (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y p.1 p.2 ∧ y p.2 < y p.1}
          + (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y p.1 p.2 ∧ y p.1 = y p.2} := by
    intro p
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
      (add_le_add_left (measure_union_le _ _) _))
    intro y hy
    rcases lt_trichotomy (y p.1) (y p.2) with h | h | h
    · exact Or.inl (Or.inl ⟨hy, h⟩)
    · exact Or.inr ⟨hy, h⟩
    · exact Or.inl (Or.inr ⟨hy, h⟩)
  refine (sum_le_sum fun p _ => h3 p).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have r1 : ∑ p : Fin (n + 1) × Fin (n + 1),
      (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y p.1 p.2 ∧ y p.1 < y p.2}
        = meanPos μ n (fun _ _ _ => True) := by
    unfold meanPos
    rw [← Fintype.sum_prod_type']
    simp only [and_true]
  have r2 : ∑ p : Fin (n + 1) × Fin (n + 1),
      (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y p.1 p.2 ∧ y p.2 < y p.1}
        = meanPos μ n (fun _ _ _ => True) := by
    rw [← r1]
    simp_rw [measure_fall]
    exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)) _ _
      fun p => rfl
  rw [r1, r2, two_mul]
  exact add_le_add_right (sum_flat_le μ) _

end Shepp.Hull
