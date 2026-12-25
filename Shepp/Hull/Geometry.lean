import Shepp.Records

/-!
# Edges of the least concave majorant

`IsEdge y i j`: the points `(i, y i)` and `(j, y j)` are the ends of an edge of the least concave
majorant of the points `(l, y l)`, `0 ≤ l ≤ n`. An edge with further points on it counts once.
-/

open MeasureTheory Finset

namespace Shepp.Hull

variable {n : ℕ}

/-- `(i, j)` is an edge of the least concave majorant of the points `(l, y l)`: all points are on or below
the line through the points `i < j`, and the points on this line lie between them. -/
def IsEdge (y : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) : Prop :=
  i < j ∧ ∀ l : Fin (n + 1),
    (y l - y i) * ((j : ℝ) - (i : ℝ)) ≤ (y j - y i) * ((l : ℝ) - (i : ℝ)) ∧
    ((y l - y i) * ((j : ℝ) - (i : ℝ)) = (y j - y i) * ((l : ℝ) - (i : ℝ)) → i ≤ l ∧ l ≤ j)

open Classical in
/-- The number of edges. -/
noncomputable def edgeCount (y : Fin (n + 1) → ℝ) : ℕ :=
  #(univ.filter fun p : Fin (n + 1) × Fin (n + 1) => IsEdge y p.1 p.2)

/-- The mean number of edges for independent heights of law `μ`. -/
noncomputable def expectedEdges (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ y : Fin (n + 1) → ℝ, (edgeCount y : ℝ) ∂(Measure.pi fun _ => μ)

/-- The height of the line through the points `i` and `j` at the abscissa `x`. -/
noncomputable def line (y : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (x : ℝ) : ℝ :=
  y i + (y j - y i) / ((j : ℝ) - (i : ℝ)) * (x - (i : ℝ))

lemma cast_lt {i j : Fin (n + 1)} (h : i < j) : (i : ℝ) < (j : ℝ) := by exact_mod_cast h

lemma cast_le {i j : Fin (n + 1)} (h : i ≤ j) : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast h

lemma cast_rev (i : Fin (n + 1)) : ((Fin.rev i : Fin (n + 1)) : ℝ) = (n : ℝ) - (i : ℝ) := by
  have h : ((Fin.rev i : Fin (n + 1)) : ℕ) + (i : ℕ) = n := by
    rw [Fin.val_rev]; omega
  have h' : (((Fin.rev i : Fin (n + 1)) : ℕ) : ℝ) + ((i : ℕ) : ℝ) = n := by exact_mod_cast h
  linarith

theorem edge_right_unique {y : Fin (n + 1) → ℝ} {i j j' : Fin (n + 1)} (h : IsEdge y i j)
    (h' : IsEdge y i j') : j = j' := by
  have h1 := h.2 j'
  have h2 := h'.2 j
  have e := le_antisymm h1.1 h2.1
  exact le_antisymm (h2.2 e.symm).2 (h1.2 e).2

theorem edge_left_unique {y : Fin (n + 1) → ℝ} {i i' j : Fin (n + 1)} (h : IsEdge y i j)
    (h' : IsEdge y i' j) : i = i' := by
  have h1 := h.2 i'
  have h2 := h'.2 i
  have k1 := h1.1
  have k2 := h2.1
  refine le_antisymm (h1.2 (le_antisymm k1 ?_)).1 (h2.2 (le_antisymm k2 ?_)).1 <;> linarith

theorem edge_flat_unique {y : Fin (n + 1) → ℝ} {i j i' j' : Fin (n + 1)} (h : IsEdge y i j)
    (h' : IsEdge y i' j') (e : y i = y j) (e' : y i' = y j') : i = i' ∧ j = j' := by
  have key : ∀ {i j : Fin (n + 1)}, IsEdge y i j → y i = y j → ∀ l, y l ≤ y i ∧
      (y l = y i → i ≤ l ∧ l ≤ j) := by
    intro i j h e l
    have hd := sub_pos.2 (cast_lt h.1)
    have h1 := h.2 l
    rw [← e, sub_self, zero_mul] at h1
    refine ⟨?_, fun h2 => h1.2 (by rw [h2]; ring)⟩
    by_contra hc
    have := mul_pos (sub_pos.2 (not_le.1 hc)) hd
    linarith [h1.1]
  have eq : y i = y i' := le_antisymm (key h' e' i).1 (key h e i').1
  exact ⟨le_antisymm ((key h e i').2 eq.symm).1 ((key h' e' i).2 eq).1,
    le_antisymm ((key h' e' j).2 (by rw [← e, eq])).2 ((key h e j').2 (by rw [← e', eq])).2⟩

lemma edge_rev_aux {y : Fin (n + 1) → ℝ} {i j : Fin (n + 1)} (h : IsEdge y i j) :
    IsEdge (fun l => y (Fin.rev l)) (Fin.rev j) (Fin.rev i) := by
  refine ⟨Fin.rev_lt_rev.2 h.1, fun l => ?_⟩
  have h1 := h.2 (Fin.rev l)
  simp only [Fin.rev_rev, cast_rev] at h1 ⊢
  refine ⟨by linarith [h1.1], fun e => ?_⟩
  have h2 := h1.2 (by linarith)
  exact ⟨Fin.rev_le_iff.2 h2.2, Fin.le_rev_iff.2 h2.1⟩

theorem edge_rev {y : Fin (n + 1) → ℝ} {i j : Fin (n + 1)} :
    IsEdge (fun l => y (Fin.rev l)) (Fin.rev j) (Fin.rev i) ↔ IsEdge y i j := by
  refine ⟨fun h => ?_, edge_rev_aux⟩
  have := edge_rev_aux h
  simpa only [Fin.rev_rev] using this

theorem edge_record {y : Fin (n + 1) → ℝ} {i j : Fin (n + 1)} (h : IsEdge y i j) (hp : y i < y j) :
    (∀ l < j, y l < y j) ∧ ∀ l < i, y l < y i := by
  have hd := sub_pos.2 (cast_lt h.1)
  have hs := sub_pos.2 hp
  constructor
  · intro l hl
    have h1 := (h.2 l).1
    have h2 := mul_pos hs (sub_pos.2 (cast_lt hl))
    by_contra hc
    have := mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) hd.le
    nlinarith
  · intro l hl
    have h1 := (h.2 l).1
    have h2 := mul_pos hs (sub_pos.2 (cast_lt hl))
    by_contra hc
    have := mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) hd.le
    nlinarith

/-- All points are on or below the line through an edge. -/
lemma le_line {y : Fin (n + 1) → ℝ} {i j : Fin (n + 1)} (h : IsEdge y i j) (l : Fin (n + 1)) :
    y l ≤ line y i j l := by
  have hd := sub_pos.2 (cast_lt h.1)
  have h1 := (h.2 l).1
  unfold line
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hd]
  exact h1

/-- The line through a rising edge is highest at the right end. -/
lemma le_line_right {y : Fin (n + 1) → ℝ} {i j : Fin (n + 1)} (h : IsEdge y i j) (hp : y i < y j)
    (l : Fin (n + 1)) : y l ≤ line y i j n := by
  refine (le_line h l).trans ?_
  have hd := sub_pos.2 (cast_lt h.1)
  have hl : (l : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 l.2
  unfold line
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right hl (i : ℝ)) (div_pos (sub_pos.2 hp) hd).le
  linarith

theorem measurableSet_edge (i j : Fin (n + 1)) :
    MeasurableSet {y : Fin (n + 1) → ℝ | IsEdge y i j} := by
  have hl : ∀ l : Fin (n + 1), Measurable fun y : Fin (n + 1) → ℝ => y l := measurable_pi_apply
  have h1 : ∀ l : Fin (n + 1),
      Measurable fun y : Fin (n + 1) → ℝ => (y l - y i) * ((j : ℝ) - (i : ℝ)) :=
    fun l => ((hl l).sub (hl i)).mul_const _
  have h2 : ∀ l : Fin (n + 1),
      Measurable fun y : Fin (n + 1) → ℝ => (y j - y i) * ((l : ℝ) - (i : ℝ)) :=
    fun l => ((hl j).sub (hl i)).mul_const _
  have e : {y : Fin (n + 1) → ℝ | IsEdge y i j} = {y | i < j} ∩ ⋂ l : Fin (n + 1),
      ({y | (y l - y i) * ((j : ℝ) - (i : ℝ)) ≤ (y j - y i) * ((l : ℝ) - (i : ℝ))} ∩
        ({y | (y l - y i) * ((j : ℝ) - (i : ℝ)) = (y j - y i) * ((l : ℝ) - (i : ℝ))}ᶜ ∪
          {y | i ≤ l ∧ l ≤ j})) := by
    ext y
    simp only [IsEdge, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, imp_iff_not_or]
  rw [e]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun l => ?_)
  exact (measurableSet_le (h1 l) (h2 l)).inter
    ((measurableSet_eq_fun (h1 l) (h2 l)).compl.union (MeasurableSet.const _))

lemma measurableSet_rise (i j : Fin (n + 1)) :
    MeasurableSet {y : Fin (n + 1) → ℝ | IsEdge y i j ∧ y i < y j} :=
  (measurableSet_edge i j).inter (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))

end Shepp.Hull
