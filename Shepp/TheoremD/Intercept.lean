import Shepp.Hull.Few

/-!
# Rising edges with a low intercept

One more point on the right destroys rising edges only if it is a new maximum. One more point on
the left of height at least `u` destroys all rising edges whose line has an intercept below `u`. So
the mean number of rising edges with intercept below `u` is at most `2 / μ (Ici u)`, for every
number of points and every law.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace Shepp.Hull

variable {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma meanPos_true : meanPos μ n (fun _ _ _ => True)
    = ∑ i, ∑ j, (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y i j ∧ y i < y j} := by
  simp [meanPos]

/-- Leaving out one coordinate. -/
lemma measurePreserving_drop (k : Fin (n + 2)) :
    MeasurePreserving (fun (y : Fin (n + 2) → ℝ) (l : Fin (n + 1)) => y (k.succAbove l))
      (Measure.pi fun _ : Fin (n + 2) => μ) (Measure.pi fun _ : Fin (n + 1) => μ) :=
  measurePreserving_snd.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) k)

lemma measure_drop_inter (k : Fin (n + 2)) (S : Set ℝ) (E : Set (Fin (n + 1) → ℝ)) :
    (Measure.pi fun _ : Fin (n + 2) => μ) {y | y k ∈ S ∧ (fun l => y (k.succAbove l)) ∈ E}
      = μ S * (Measure.pi fun _ : Fin (n + 1) => μ) E := by
  rw [← Measure.prod_prod]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) k).measure_preimage_equiv (S ×ˢ E)

/-- A new last point that is not a strict maximum keeps every rising edge. -/
lemma edge_snoc {y : Fin (n + 2) → ℝ} {i j : Fin (n + 1)}
    (h : IsEdge (fun l => y ((Fin.last (n + 1)).succAbove l)) i j)
    (hp : y ((Fin.last (n + 1)).succAbove i) < y ((Fin.last (n + 1)).succAbove j))
    (hl : ∃ l : Fin (n + 1), y (Fin.last (n + 1)) ≤ y ((Fin.last (n + 1)).succAbove l)) :
    IsEdge y i.castSucc j.castSucc := by
  simp only [Fin.succAbove_last] at h hp hl
  refine ⟨Fin.castSucc_lt_castSucc_iff.2 h.1, fun m => ?_⟩
  induction m using Fin.lastCases with
  | last =>
    obtain ⟨l, hl⟩ := hl
    have h1 := (h.2 l).1
    have hd := sub_pos.2 (cast_lt h.1)
    have hln : (l : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 l.2
    have h2 : (y (Fin.last (n + 1)) - y i.castSucc) * ((j : ℝ) - i)
        ≤ (y l.castSucc - y i.castSucc) * ((j : ℝ) - i) :=
      mul_le_mul_of_nonneg_right (by linarith) hd.le
    have h3 : (y j.castSucc - y i.castSucc) * ((l : ℝ) - i)
        < (y j.castSucc - y i.castSucc) * (((n + 1 : ℕ) : ℝ) - i) :=
      mul_lt_mul_of_pos_left (by push_cast; linarith) (sub_pos.2 hp)
    have h4 : (y (Fin.last (n + 1)) - y i.castSucc) * ((j : ℝ) - i)
        < (y j.castSucc - y i.castSucc) * (((n + 1 : ℕ) : ℝ) - i) := h2.trans_lt (h1.trans_lt h3)
    simp only [Fin.val_castSucc, Fin.val_last]
    exact ⟨h4.le, fun e => absurd e h4.ne⟩
  | cast m =>
    have h1 := h.2 m
    simp only [Fin.val_castSucc, Fin.castSucc_le_castSucc_iff]
    exact h1

theorem meanPos_le_succ :
    meanPos μ n (fun _ _ _ => True) ≤ meanPos μ (n + 1) (fun _ _ _ => True) + 1 := by
  rw [meanPos_true, meanPos_true]
  set P := Measure.pi fun _ : Fin (n + 2) => μ with hP
  set L := Fin.last (n + 1) with hL
  set E : Fin (n + 1) → Fin (n + 1) → Set (Fin (n + 2) → ℝ) := fun i j =>
    {y | IsEdge (fun l => y (L.succAbove l)) i j ∧ y (L.succAbove i) < y (L.succAbove j)} with hE
  have mE : ∀ i j, MeasurableSet (E i j) := fun i j =>
    (measurePreserving_drop μ L).measurable (measurableSet_rise i j)
  have h1 : ∀ i j : Fin (n + 1), (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y i j ∧ y i < y j}
      ≤ P {y | IsEdge y i.castSucc j.castSucc ∧ y i.castSucc < y j.castSucc}
        + P (E i j ∩ topSet L L) := by
    intro i j
    rw [← (measurePreserving_drop μ L).measure_preimage (measurableSet_rise i j).nullMeasurableSet]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro y hy
    by_cases h : ∃ l : Fin (n + 1), y L ≤ y (L.succAbove l)
    · refine Or.inl ⟨edge_snoc hy.1 hy.2 h, ?_⟩
      have := hy.2
      simpa only [hL, Fin.succAbove_last] using this
    · refine Or.inr ⟨hy, fun l _ hl => ?_⟩
      push Not at h
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hl
      exact h m
  have h2 : ∑ i, ∑ j, P (E i j ∩ topSet L L) ≤ 1 := by
    rw [sum_comm]
    have h3 : ∀ j, ∑ i, P (E i j ∩ topSet L L) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
      intro j
      refine (sum_measure_le P univ (fun i _ => (mE i j).inter (measurableSet_topSet L L)) ?_
        fun i _ => Set.inter_subset_right).trans ((measure_topSet_le μ L).trans (le_of_eq ?_))
      · intro i _ i' _ hne
        exact Set.disjoint_left.2 fun y h1 h2 => hne (edge_left_unique h1.1.1 h2.1.1)
      · congr 2
        simp only [hL, Fin.val_last]; push_cast; ring
    refine (sum_le_sum fun j _ => h3 j).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_one_div, div_le_one (by positivity)]
    push_cast; linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j).trans ?_
  simp_rw [sum_add_distrib]
  refine add_le_add ?_ h2
  rw [Fin.sum_univ_castSucc (n := n + 1)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) zero_le
  rw [Fin.sum_univ_castSucc (n := n + 1)]
  exact le_add_of_nonneg_right zero_le

/-- An edge that does not start at the first point is an edge of the other points. -/
lemma edge_tail {y : Fin (n + 2) → ℝ} {i j : Fin (n + 1)} (h : IsEdge y i.succ j.succ) :
    IsEdge (fun l => y ((0 : Fin (n + 2)).succAbove l)) i j := by
  simp only [Fin.succAbove_zero]
  refine ⟨Fin.succ_lt_succ_iff.1 h.1, fun m => ?_⟩
  have h1 := h.2 m.succ
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.succ_le_succ_iff,
    add_sub_add_right_eq_sub] at h1
  exact h1

theorem meanPos_succ_add_le (u : ℝ) : meanPos μ (n + 1) (fun _ _ _ => True)
    + μ (Set.Ici u) * meanPos μ n (fun i j y => line y i j 0 < u)
      ≤ 1 + meanPos μ n (fun _ _ _ => True) := by
  set P := Measure.pi fun _ : Fin (n + 2) => μ with hP
  set z0 : Fin (n + 2) := 0 with hz0
  have h0 : ∑ j, P {y | IsEdge y 0 j ∧ y 0 < y j} ≤ 1 := by
    have h := sum_right_le (n := n + 1) μ (R := fun _ _ _ => True) 0 (A := Set.univ)
      MeasurableSet.univ fun _ _ _ _ _ => Set.mem_univ _
    simp only [and_true] at h
    exact h.trans prob_le_one
  set E : Fin (n + 1) → Fin (n + 1) → Set (Fin (n + 2) → ℝ) := fun i j =>
    {y | y 0 ∈ Set.Ici u ∧ (fun l => y (z0.succAbove l)) ∈
      {y : Fin (n + 1) → ℝ | IsEdge y i j ∧ y i < y j ∧ line y i j 0 < u}} with hE
  have h1 : ∀ i j : Fin (n + 1), P {y | IsEdge y i.succ j.succ ∧ y i.succ < y j.succ} + P (E i j)
      ≤ (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y i j ∧ y i < y j} := by
    intro i j
    rw [← (measurePreserving_drop μ z0).measure_preimage (measurableSet_rise i j).nullMeasurableSet]
    have hd : Disjoint {y : Fin (n + 2) → ℝ | IsEdge y i.succ j.succ ∧ y i.succ < y j.succ}
        (E i j) := by
      refine Set.disjoint_left.2 fun y h1 h2 => ?_
      obtain ⟨h3, h4, h5, h6⟩ := h2
      have hl := le_line h1.1 0
      have hij := sub_pos.2 (cast_lt h4.1)
      simp only [hz0, Fin.succAbove_zero, line, Set.mem_Ici] at h3 h6
      simp only [line, Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
        add_sub_add_right_eq_sub] at hl
      have hs := div_pos (sub_pos.2 h1.2) hij
      nlinarith
    rw [← measure_union' hd (measurableSet_rise i.succ j.succ)]
    refine measure_mono (Set.union_subset ?_ ?_)
    · intro y hy
      refine ⟨edge_tail hy.1, ?_⟩
      have := hy.2
      simpa only [hz0, Fin.succAbove_zero] using this
    · intro y hy
      exact ⟨hy.2.1, hy.2.2.1⟩
  have e1 : meanPos μ (n + 1) (fun _ _ _ => True) = ∑ j, P {y | IsEdge y 0 j ∧ y 0 < y j}
      + ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        P {y | IsEdge y i.succ j.succ ∧ y i.succ < y j.succ} := by
    rw [meanPos_true, Fin.sum_univ_succ (n := n + 1)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ (n := n + 1)]
    have : {y : Fin (n + 2) → ℝ | IsEdge y i.succ 0 ∧ y i.succ < y 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => absurd h.1.1 (Fin.not_lt_zero _)
    rw [this, measure_empty, zero_add]
  have e2 : μ (Set.Ici u) * meanPos μ n (fun i j y => line y i j 0 < u)
      = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), P (E i j) := by
    unfold meanPos
    simp_rw [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact (measure_drop_inter μ z0 _ _).symm
  rw [e1, e2, meanPos_true, add_assoc, ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  exact add_le_add h0 (sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j)

/-- **Few rising edges have a low intercept**, for every law and every number of points. -/
theorem meanPos_intercept (u : ℝ) :
    μ (Set.Ici u) * meanPos μ n (fun i j y => line y i j 0 < u) ≤ 2 := by
  have h1 := meanPos_succ_add_le (n := n) μ u
  have h2 := meanPos_le_succ (n := n) μ
  have hfin : meanPos μ (n + 1) (fun _ _ _ => True) ≠ ∞ := by
    unfold meanPos
    exact (ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ => measure_lt_top _ _).ne
  refine (ENNReal.add_le_add_iff_left hfin).1 (h1.trans ((add_le_add_right h2 1).trans
    (le_of_eq ?_)))
  rw [← one_add_one_eq_two]; ring

theorem meanPos_above (c : ℝ) :
    meanPos μ n (fun _ j y => c < y j) ≤ ENNReal.ofReal (2 * Real.log (n + 2)) := by
  refine (meanPos_high μ c).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := T_le_one μ c
  have h0 := T_nonneg μ c
  have : Real.log (1 + (n + 1) * T μ c) ≤ Real.log (n + 2) := by
    refine Real.log_le_log (by positivity) ?_
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith

lemma ofReal_expectedEdges (n : ℕ) : ENNReal.ofReal (expectedEdges μ n)
    = ∑ p : Fin (n + 1) × Fin (n + 1), (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y p.1 p.2} := by
  classical
  have hm : ∀ p : Fin (n + 1) × Fin (n + 1),
      MeasurableSet {y : Fin (n + 1) → ℝ | IsEdge y p.1 p.2} := fun p => measurableSet_edge _ _
  have e : ∀ y : Fin (n + 1) → ℝ, (edgeCount y : ℝ) = ∑ p : Fin (n + 1) × Fin (n + 1),
      ({y | IsEdge y p.1 p.2} : Set (Fin (n + 1) → ℝ)).indicator (fun _ => (1 : ℝ)) y := by
    intro y
    simp [edgeCount, Set.indicator_apply]
  have e1 : expectedEdges μ n = ∑ p : Fin (n + 1) × Fin (n + 1),
      (Measure.pi fun _ : Fin (n + 1) => μ).real {y | IsEdge y p.1 p.2} := by
    unfold expectedEdges
    simp_rw [e]
    rw [integral_finsetSum _ fun p _ => (integrable_const 1).indicator (hm p)]
    refine sum_congr rfl fun p _ => ?_
    rw [integral_indicator_const _ (hm p)]
    simp
  rw [e1, ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
  simp_rw [ofReal_measureReal (measure_ne_top _ _)]

/-- Rising and falling edges are equally many in the mean. -/
theorem two_meanPos_le (n : ℕ) :
    2 * meanPos μ n (fun _ _ _ => True) ≤ ENNReal.ofReal (expectedEdges μ n) := by
  have r1 : ∑ p : Fin (n + 1) × Fin (n + 1),
      (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y p.1 p.2 ∧ y p.1 < y p.2}
        = meanPos μ n (fun _ _ _ => True) := by
    rw [meanPos_true, ← Fintype.sum_prod_type']
  have r2 : ∑ p : Fin (n + 1) × Fin (n + 1),
      (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y p.1 p.2 ∧ y p.2 < y p.1}
        = meanPos μ n (fun _ _ _ => True) := by
    rw [← r1]
    simp_rw [measure_fall]
    exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)) _ _
      fun p => rfl
  rw [ofReal_expectedEdges, two_mul]
  nth_rewrite 1 [← r1]
  rw [← r2, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← measure_union' _ (measurableSet_rise p.1 p.2)]
  · exact measure_mono (Set.union_subset (fun y h => h.1) fun y h => h.1)
  · exact Set.disjoint_left.2 fun y h1 h2 => lt_asymm h1.2 h2.2

end Shepp.Hull
