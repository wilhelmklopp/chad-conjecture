import Shepp.Exponents.Basic

/-!
# The number of changes of side of the path

The path is piecewise linear with at most `N` corners, so it changes sides at most `2 * N + 1` times.
The number of changes of side is a bounded measurable function of the point of the cube.
-/

open MeasureTheory Finset Filter Topology

namespace Shepp

open ContinuousModel (sn sig measurable_sn integrable_of_bdd)

variable {N : ℕ}

@[fun_prop]
theorem continuous_path (b w : Fin N → ℝ) : Continuous (path b w) := by
  unfold path
  fun_prop

theorem measurable_path (b : Fin N → ℝ) (r : ℝ) : Measurable fun w : Fin N → ℝ => path b w r := by
  unfold path
  refine Finset.measurable_sum _ fun j _ => ?_
  have h : Measurable fun w : Fin N → ℝ => sn (w j) := measurable_sn.comp (measurable_pi_apply j)
  fun_prop

/-! ### Alternating points -/

theorem Alternates.mono_set {X : ℝ → ℝ} {A A' : Set ℝ} {s : ℕ} (hA : A ⊆ A') (h : Alternates X A s) :
    Alternates X A' s := by
  obtain ⟨r, h1, h2, h3⟩ := h
  exact ⟨r, h1, fun i => hA (h2 i), h3⟩

theorem Alternates.of_le {X : ℝ → ℝ} {A : Set ℝ} {s s' : ℕ} (hs : s' ≤ s) (h : Alternates X A s) :
    Alternates X A s' := by
  obtain ⟨r, h1, h2, h3⟩ := h
  exact ⟨fun i => r (Fin.castLE (by omega) i), fun i j hij => h1 hij, fun i => h2 _,
    fun i => h3 (Fin.castLE hs i)⟩

theorem alternates_zero {X : ℝ → ℝ} {A : Set ℝ} (hA : A.Nonempty) : Alternates X A 0 := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨fun _ => a, Subsingleton.strictMono (α := Fin 1) _, fun _ => ha, fun i => i.elim0⟩

/-- One more point on the other side. -/
theorem alternates_snoc {X : ℝ → ℝ} {A : Set ℝ} {s : ℕ} {r : Fin (s + 1) → ℝ} (h1 : StrictMono r)
    (h2 : ∀ i, r i ∈ A) (h3 : ∀ i : Fin s, X (r i.castSucc) * X (r i.succ) < 0) {R : ℝ}
    (hR : r (Fin.last s) < R) (hRA : R ∈ A) (hX : X (r (Fin.last s)) * X R < 0) :
    Alternates X A (s + 1) := by
  refine ⟨Fin.snoc (α := fun _ => ℝ) r R, Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact hR
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact h1 (Fin.castSucc_lt_succ)
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact hRA
    · rw [Fin.snoc_castSucc]
      exact h2 j
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact hX
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact h3 j

/-- The path is linear between two times without a kick in between. -/
theorem path_between (b w : Fin N → ℝ) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h : ∀ j, 1 - |w j| ≤ z → 1 - |w j| ≤ x) :
    (z - x) * path b w y = (z - y) * path b w x + (y - x) * path b w z := by
  unfold path
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases le_or_gt (1 - |w j|) z with hz | hz
  · have hx := h j hz
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- The path changes sides at most `2 * N + 1` times. -/
theorem alternates_le {b w : Fin N → ℝ} {A : Set ℝ} {s : ℕ} (h : Alternates (path b w) A s) :
    s ≤ 2 * N + 1 := by
  classical
  obtain ⟨r, hr, -, hs⟩ := h
  set K : ℝ → Finset (Fin N) := fun t => {j | 1 - |w j| ≤ t} with hK
  have key : ∀ k (hk : 2 * k ≤ s), k ≤ #(K (r ⟨2 * k, by omega⟩)) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      refine (Nat.succ_le_succ (ih (by omega))).trans (Nat.succ_le_iff.2 ?_)
      have h01 : r ⟨2 * k, by omega⟩ < r ⟨2 * k + 1, by omega⟩ := hr (Fin.mk_lt_mk.2 (by omega))
      have h12 : r ⟨2 * k + 1, by omega⟩ < r ⟨2 * (k + 1), by omega⟩ :=
        hr (Fin.mk_lt_mk.2 (by omega))
      have p1 : path b w (r ⟨2 * k, by omega⟩) * path b w (r ⟨2 * k + 1, by omega⟩) < 0 :=
        hs ⟨2 * k, by omega⟩
      have p2 : path b w (r ⟨2 * k + 1, by omega⟩) * path b w (r ⟨2 * (k + 1), by omega⟩) < 0 :=
        hs ⟨2 * k + 1, by omega⟩
      generalize r ⟨2 * k, by omega⟩ = x at *
      generalize r ⟨2 * k + 1, by omega⟩ = y at *
      generalize r ⟨2 * (k + 1), by omega⟩ = z at *
      by_contra hc
      have hsub : K x ⊆ K z := fun j hj => by
        have := (mem_filter.1 hj).2
        exact mem_filter.2 ⟨mem_univ _, by linarith⟩
      have heq := eq_of_subset_of_card_le hsub (not_lt.1 hc)
      have hb := path_between b w h01.le h12.le fun j hj => by
        have : j ∈ K x := heq ▸ mem_filter.2 ⟨mem_univ _, hj⟩
        exact (mem_filter.1 this).2
      have e : (z - x) * path b w y ^ 2
          = (z - y) * (path b w x * path b w y) + (y - x) * (path b w y * path b w z) := by
        linear_combination path b w y * hb
      have n1 := mul_neg_of_pos_of_neg (sub_pos.2 h12) p1
      have n2 := mul_neg_of_pos_of_neg (sub_pos.2 h01) p2
      have n3 := mul_nonneg (sub_pos.2 (h01.trans h12)).le (sq_nonneg (path b w y))
      linarith
  have h1 := key (s / 2) (by omega)
  have h2 : #(K (r ⟨2 * (s / 2), by omega⟩)) ≤ N :=
    (card_le_univ _).trans_eq (Fintype.card_fin N)
  omega

/-! ### The number of changes of side -/

theorem bddAbove_alternates (b w : Fin N → ℝ) (A : Set ℝ) :
    BddAbove {s | Alternates (path b w) A s} := ⟨2 * N + 1, fun _ h => alternates_le h⟩

theorem alternates_crossings {b w : Fin N → ℝ} {A : Set ℝ} (h : Alternates (path b w) A 0) :
    Alternates (path b w) A (crossings (path b w) A) :=
  Nat.sSup_mem ⟨0, h⟩ (bddAbove_alternates b w A)

theorem le_crossings {b w : Fin N → ℝ} {A : Set ℝ} {s : ℕ} (h : Alternates (path b w) A s) :
    s ≤ crossings (path b w) A := le_csSup (bddAbove_alternates b w A) h

theorem crossings_le (b w : Fin N → ℝ) (A : Set ℝ) : crossings (path b w) A ≤ 2 * N + 1 := by
  rcases Set.eq_empty_or_nonempty {s | Alternates (path b w) A s} with h | h
  · rw [crossings, h]
    simp
  · exact csSup_le h fun _ hs => alternates_le hs

theorem le_crossings_iff {b w : Fin N → ℝ} {A : Set ℝ} (hA : A.Nonempty) {s : ℕ} :
    s ≤ crossings (path b w) A ↔ Alternates (path b w) A s :=
  ⟨fun h => (alternates_crossings (alternates_zero hA)).of_le h, le_crossings⟩

/-! ### Measurability -/

/-- On an open set rational times are enough. -/
theorem Alternates.exists_rat {X : ℝ → ℝ} (hX : Continuous X) {A : Set ℝ} (hA : IsOpen A) {s : ℕ}
    (h : Alternates X A s) : ∃ q : Fin (s + 1) → ℚ, StrictMono (fun i => (q i : ℝ)) ∧
      (∀ i, (q i : ℝ) ∈ A) ∧ ∀ i : Fin s, X (q i.castSucc) * X (q i.succ) < 0 := by
  obtain ⟨r, h1, h2, h3⟩ := h
  have hU : IsOpen {r : Fin (s + 1) → ℝ | (∀ i : Fin s, r i.castSucc < r i.succ) ∧ (∀ i, r i ∈ A) ∧
      ∀ i : Fin s, X (r i.castSucc) * X (r i.succ) < 0} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_iInter_of_finite fun i => ?_).inter
      ((isOpen_iInter_of_finite fun i => ?_).inter (isOpen_iInter_of_finite fun i => ?_))
    · exact isOpen_lt (continuous_apply _) (continuous_apply _)
    · exact hA.preimage (continuous_apply i)
    · exact isOpen_lt ((hX.comp (continuous_apply _)).mul (hX.comp (continuous_apply _)))
        continuous_const
  have hD : DenseRange (Pi.map fun (_ : Fin (s + 1)) (q : ℚ) => (q : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, q1, q2, q3⟩ := hD.exists_mem_open hU ⟨r, fun i => h1 Fin.castSucc_lt_succ, h2, h3⟩
  exact ⟨q, Fin.strictMono_iff_lt_succ.2 q1, q2, q3⟩

theorem measurableSet_alternates (b : Fin N → ℝ) {A : Set ℝ} (hA : IsOpen A) (s : ℕ) :
    MeasurableSet {w : Fin N → ℝ | Alternates (path b w) A s} := by
  have e : {w : Fin N → ℝ | Alternates (path b w) A s}
      = ⋃ q : {q : Fin (s + 1) → ℚ // StrictMono (fun i => (q i : ℝ)) ∧ ∀ i, (q i : ℝ) ∈ A},
        ⋂ i : Fin s, {w | path b w (q.1 i.castSucc) * path b w (q.1 i.succ) < 0} := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨q, h1, h2, h3⟩ := h.exists_rat (continuous_path b w) hA
      exact ⟨⟨q, h1, h2⟩, h3⟩
    · rintro ⟨⟨q, h1, h2⟩, h3⟩
      exact ⟨fun i => q i, h1, h2, h3⟩
  rw [e]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iInter fun i =>
    measurableSet_lt ((measurable_path b _).mul (measurable_path b _)) measurable_const

theorem measurable_crossings_of_isOpen (b : Fin N → ℝ) {A : Set ℝ} (hA : IsOpen A)
    (hA' : A.Nonempty) : Measurable fun w : Fin N → ℝ => (crossings (path b w) A : ℝ) := by
  refine measurable_from_top.comp (measurable_of_Ici (f := fun w => crossings (path b w) A) fun s => ?_)
  have e : (fun w : Fin N → ℝ => crossings (path b w) A) ⁻¹' Set.Ici s
      = {w | Alternates (path b w) A s} := by
    ext w
    exact le_crossings_iff hA'
  rw [e]
  exact measurableSet_alternates b hA s

theorem alternates_Ioc_iff {X : ℝ → ℝ} (hX : Continuous X) (s : ℕ) :
    Alternates X (Set.Ioc 0 1) s ↔ Alternates X (Set.Ioo 0 1) s := by
  refine ⟨fun h => ?_, fun h => h.mono_set Set.Ioo_subset_Ioc_self⟩
  obtain ⟨r, h1, h2, h3⟩ := h
  have e1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i, 0 < r i - δ := eventually_all.2 fun i =>
    ((by fun_prop : Continuous fun δ : ℝ => r i - δ).tendsto' 0 (r i) (sub_zero _)).eventually_const_lt
      (h2 i).1
  have e2 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i : Fin s, X (r i.castSucc - δ) * X (r i.succ - δ) < 0 :=
    eventually_all.2 fun i =>
      ((by fun_prop : Continuous fun δ : ℝ => X (r i.castSucc - δ) * X (r i.succ - δ)).tendsto' 0
        (X (r i.castSucc) * X (r i.succ)) (by simp)).eventually_lt_const (h3 i)
  obtain ⟨δ, ⟨d1, d2⟩, d3⟩ :=
    (((e1.and e2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have d3 : 0 < δ := d3
  exact ⟨fun i => r i - δ, fun i j hij => sub_lt_sub_right (h1 hij) δ,
    fun i => ⟨d1 i, by linarith [(h2 i).2]⟩, d2⟩

theorem crossings_Ioc {X : ℝ → ℝ} (hX : Continuous X) :
    crossings X (Set.Ioc 0 1) = crossings X (Set.Ioo 0 1) := by
  simp only [crossings, alternates_Ioc_iff hX]

theorem measurable_crossings (b : Fin N → ℝ) :
    Measurable fun w : Fin N → ℝ => (crossings (path b w) (Set.Ioi 0) : ℝ) :=
  measurable_crossings_of_isOpen b isOpen_Ioi ⟨1, Set.mem_Ioi.2 one_pos⟩

theorem measurable_crossings_Ioc (b : Fin N → ℝ) :
    Measurable fun w : Fin N → ℝ => (crossings (path b w) (Set.Ioc 0 1) : ℝ) := by
  simp only [crossings_Ioc (continuous_path _ _)]
  exact measurable_crossings_of_isOpen b isOpen_Ioo ⟨1 / 2, by norm_num, by norm_num⟩

theorem abs_crossings_le (b w : Fin N → ℝ) (A : Set ℝ) :
    |(crossings (path b w) A : ℝ)| ≤ 2 * N + 1 := by
  rw [Nat.abs_cast]
  exact_mod_cast crossings_le b w A

theorem integrable_crossings (b : Fin N → ℝ) :
    Integrable (fun w : Fin N → ℝ => (crossings (path b w) (Set.Ioi 0) : ℝ)) (cube N) :=
  integrable_of_bdd (measurable_crossings b) fun w => abs_crossings_le b w _

theorem integrable_crossings_Ioc (b : Fin N → ℝ) :
    Integrable (fun w : Fin N → ℝ => (crossings (path b w) (Set.Ioc 0 1) : ℝ)) (cube N) :=
  integrable_of_bdd (measurable_crossings_Ioc b) fun w => abs_crossings_le b w _

end Shepp
