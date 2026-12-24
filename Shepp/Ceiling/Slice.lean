import Shepp.Ceiling.Basic

/-! # Slices of the cube -/

open MeasureTheory Finset
namespace Shepp

variable {m N : ℕ}

namespace Slice

/-- Inserting two coordinates in either order. -/
theorem insertNth_comm {k : ℕ} (i : Fin (k + 2)) (j : Fin (k + 1)) (s t : ℝ) (w : Fin k → ℝ) :
    (i.insertNth s (j.insertNth t w : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ)
      = (i.succAbove j).insertNth t ((j.predAbove i).insertNth s w : Fin (k + 1) → ℝ) := by
  have h1 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (i.succAbove j) t
    ((j.predAbove i).insertNth s w : Fin (k + 1) → ℝ) (j.predAbove i)
  rw [Fin.succAbove_succAbove_predAbove, Fin.insertNth_apply_same] at h1
  funext l
  revert l
  refine (Fin.forall_iff_succAbove i).2 ⟨?_, (Fin.forall_iff_succAbove j).2 ⟨?_, fun l => ?_⟩⟩
  · rw [h1, Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · have h2 := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (i.succAbove j) t
      ((j.predAbove i).insertNth s w : Fin (k + 1) → ℝ) ((j.predAbove i).succAbove l)
    rw [Fin.succAbove_succAbove_succAbove_predAbove, Fin.insertNth_apply_succAbove] at h2
    rw [h2, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- Removing two entries in either order. -/
theorem others_comm {k : ℕ} (b : Fin (k + 2) → ℝ) (i : Fin (k + 2)) (j : Fin (k + 1)) :
    others (others b (i.succAbove j)) (j.predAbove i) = others (others b i) j := by
  funext l
  simp only [others, Fin.succAbove_succAbove_succAbove_predAbove]

theorem lin_insertNth {k : ℕ} (b : Fin (k + 1) → ℝ) (j : Fin (k + 1)) (t : ℝ) (w : Fin k → ℝ) :
    lin b (j.insertNth t w) = b j * t + lin (others b j) w := by
  simp only [lin, others]
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem measurable_lin {k : ℕ} (b : Fin k → ℝ) : Measurable (lin b) := by
  unfold lin
  fun_prop

theorem measurable_insertNth {α : Type*} [MeasurableSpace α] {k : ℕ} (i : Fin (k + 1))
    {f : α → ℝ} {g : α → Fin k → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => (i.insertNth (f x) (g x) : Fin (k + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp (hf.prodMk hg)

theorem ae_cube (k : ℕ) : ∀ᵐ u ∂(cube k), ∀ l, |u l| ≤ 1 := by
  refine ae_all_iff.2 fun l => ?_
  have h1 : ∀ᵐ x ∂unif, |x| ≤ 1 := by
    refine Measure.ae_smul_measure ?_ _
    exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => abs_le.2 hx
  exact (measurePreserving_eval (fun _ : Fin k => unif) l).quasiMeasurePreserving.ae h1

open Classical in
/-- `φ` cut off outside the cube. -/
noncomputable def cut {k : ℕ} (φ : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) : ℝ :=
  if ∀ l, |u l| ≤ 1 then φ u else 0

theorem measurable_cut {k : ℕ} {φ : (Fin k → ℝ) → ℝ} (hφ : Measurable φ) :
    Measurable (cut φ) := by
  unfold cut
  refine Measurable.ite ?_ hφ measurable_const
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun l =>
    measurableSet_le (measurable_abs.comp (measurable_pi_apply l)) measurable_const

theorem cut_eq_zero {k : ℕ} (φ : (Fin k → ℝ) → ℝ) {u : Fin k → ℝ} (l : Fin k) (h : 1 < |u l|) :
    cut φ u = 0 := by
  unfold cut
  split_ifs with h'
  · exact absurd (h' l) (not_le.2 h)
  · rfl

/-- The slice as an integral over the whole space. -/
theorem slice_eq_cut {b : Fin (m + 1) → ℝ} (i : Fin (m + 1)) (hb : 0 < b i)
    (φ : (Fin (m + 1) → ℝ) → ℝ) :
    slice b φ i = (∫ u, cut φ (i.insertNth (-(lin (others b i) u) / b i) u) ∂(cube m))
      / (2 * b i) := by
  have hS : MeasurableSet {u : Fin m → ℝ | |lin (others b i) u| ≤ b i} :=
    measurableSet_le (measurable_abs.comp (measurable_lin _)) measurable_const
  unfold slice
  congr 1
  rw [← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [ae_cube m] with u hu
  have habs : |(-(lin (others b i) u) / b i)| = |lin (others b i) u| / b i := by
    rw [abs_div, abs_neg, abs_of_pos hb]
  by_cases h : |lin (others b i) u| ≤ b i
  · rw [Set.indicator_of_mem (show u ∈ {u : Fin m → ℝ | |lin (others b i) u| ≤ b i} from h)]
    have : ∀ l, |(i.insertNth (-(lin (others b i) u) / b i) u : Fin (m + 1) → ℝ) l| ≤ 1 := by
      refine (Fin.forall_iff_succAbove i).2 ⟨?_, fun l => ?_⟩
      · rw [Fin.insertNth_apply_same, habs]
        exact (div_le_one hb).2 h
      · rw [Fin.insertNth_apply_succAbove]
        exact hu l
    unfold cut
    split_ifs
    rfl
  · rw [Set.indicator_of_notMem (show u ∉ {u : Fin m → ℝ | |lin (others b i) u| ≤ b i} from h)]
    refine (cut_eq_zero φ i ?_).symm
    rw [Fin.insertNth_apply_same, habs]
    exact (one_lt_div hb).2 (not_le.1 h)

/-- An integral for `unif` of a function vanishing outside `[-1, 1]`. -/
theorem integral_unif {f : ℝ → ℝ} (hf : ∀ x, 1 < |x| → f x = 0) :
    ∫ x, f x ∂unif = 2⁻¹ * ∫ x, f x := by
  rw [unif, integral_smul_measure, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp
  · intro x hx
    refine hf x (not_le.1 fun h => hx (abs_le.1 h))

/-- The change of variables between the two solved coordinates. -/
theorem line_eq {g : ℝ → ℝ → ℝ} (h1 : ∀ s t, 1 < |s| → g s t = 0) (h2 : ∀ s t, 1 < |t| → g s t = 0)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (r : ℝ) :
    (∫ t, g (-(γ * t + r) / β) t ∂unif) / (2 * β)
      = (∫ s, g s (-(β * s + r) / γ) ∂unif) / (2 * γ) := by
  rw [integral_unif fun t ht => h2 _ t ht, integral_unif fun s hs => h1 s _ hs]
  have key : ∫ s, g s (-(β * s + r) / γ) = (γ / β) * ∫ t, g (-(γ * t + r) / β) t := by
    have e1 := Measure.integral_comp_mul_left
      (fun x => g (-(γ * (x + -r / γ) + r) / β) (x + -r / γ)) (-β / γ)
    rw [integral_add_right_eq_self (fun t => g (-(γ * t + r) / β) t) (-r / γ)] at e1
    have e2 : |(-β / γ)⁻¹| = γ / β := by
      rw [inv_div, abs_div, abs_neg, abs_of_pos hβ, abs_of_pos hγ]
    rw [e2, smul_eq_mul] at e1
    rw [← e1]
    congr 1
    funext s
    congr 1
    · field_simp
      ring
    · field_simp
      ring
  rw [key]
  field_simp

/-- The slice, integrated first over one further coordinate. -/
theorem slice_eq_iterated {k : ℕ} {b : Fin (k + 2) → ℝ} (i : Fin (k + 2)) (j : Fin (k + 1))
    (hb : 0 < b i) {φ : (Fin (k + 2) → ℝ) → ℝ} (hφ : Measurable φ)
    (hbd : ∃ K, ∀ u, (∀ j, |u j| ≤ 1) → |φ u| ≤ K) :
    slice b φ i = ∫ w, (∫ t, cut φ (i.insertNth
      (-(b (i.succAbove j) * t + lin (others (others b i) j) w) / b i)
      (j.insertNth t w : Fin (k + 1) → ℝ)) ∂unif) / (2 * b i) ∂(cube k) := by
  obtain ⟨K, hK⟩ := hbd
  rw [slice_eq_cut i hb, integral_div]
  congr 1
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => unif) j).symm
  rw [← hmp.integral_comp' (g := fun u : Fin (k + 1) → ℝ =>
    cut φ (i.insertNth (-(lin (others b i) u) / b i) u)), integral_prod_symm]
  · refine integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun t => ?_))
    change cut φ (i.insertNth (-(lin (others b i) (j.insertNth t w)) / b i)
      (j.insertNth t w : Fin (k + 1) → ℝ)) = _
    rw [lin_insertNth]
    rfl
  · refine Integrable.of_bound (C := max K 0) (Measurable.aestronglyMeasurable ?_)
      (ae_of_all _ fun p => ?_)
    · have hG : Measurable fun u : Fin (k + 1) → ℝ =>
          cut φ (i.insertNth (-(lin (others b i) u) / b i) u) :=
        (measurable_cut hφ).comp
          (measurable_insertNth i ((measurable_lin _).neg.div_const _) measurable_id)
      exact hG.comp (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm.measurable
    · rw [Real.norm_eq_abs]
      unfold cut
      split_ifs with h
      · exact (hK _ h).trans (le_max_left _ _)
      · rw [abs_zero]
        exact le_max_right _ _

theorem slice_eq_succAbove {k : ℕ} {b : Fin (k + 2) → ℝ} (hb : ∀ j, 0 < b j)
    {φ : (Fin (k + 2) → ℝ) → ℝ} (hφ : Measurable φ)
    (hbd : ∃ K, ∀ u, (∀ j, |u j| ≤ 1) → |φ u| ≤ K) (i : Fin (k + 2)) (j : Fin (k + 1)) :
    slice b φ i = slice b φ (i.succAbove j) := by
  rw [slice_eq_iterated i j (hb _) hφ hbd,
    slice_eq_iterated (i.succAbove j) (j.predAbove i) (hb _) hφ hbd]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [others_comm, Fin.succAbove_succAbove_predAbove, ← insertNth_comm]
  refine line_eq (g := fun s t => cut φ (i.insertNth s (j.insertNth t w : Fin (k + 1) → ℝ)))
    (fun s t hs => cut_eq_zero φ i ?_) (fun s t ht => cut_eq_zero φ (i.succAbove j) ?_)
    (hb i) (hb _) _
  · rwa [Fin.insertNth_apply_same]
  · rwa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]

end Slice

/-- The slice mean does not depend on the coordinate that is solved for. -/
theorem slice_eq (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j)
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ : Measurable φ) (hbd : ∃ K, ∀ u, (∀ j, |u j| ≤ 1) → |φ u| ≤ K)
    (i j : Fin (m + 1)) : slice b φ i = slice b φ j := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rcases eq_or_ne j i with rfl | hij
  · rfl
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
    exact Slice.slice_eq_succAbove hb hφ hbd i l

end Shepp
