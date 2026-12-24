import Shepp.Ceiling.Basic
import Shepp.Ceiling.Density
import Shepp.Ceiling.Slice

/-! # The increment formula with uniform times

Proof of `Fc_eq`. With `w = (e + u) / 2` (`e` fair signs, `u` uniform on the cube) the vector `w` is
again uniform on the cube and `e j` is the sign of `w j`. So `exceed b` is the probability that
`lin b w` and `sig b w = ∑ b j * sign (w j)` have opposite signs (`exceed_eq`). Integrating over one
coordinate `w i` gives two boundary terms (`bt`, which produce `exceed (others b i)` and half of the
`i`-th term of `Fc`) and a term on the slice `lin b w = 0` (`cross_succ`). The slice terms, written
with the same solved coordinate by `slice_eq`, add up to `-slice b |sig b|`, which is
`-2 * avgSign (|S| * dens b S)`.
-/

open MeasureTheory Finset

namespace Shepp.ContinuousModel

variable {m N : ℕ}

/-! ### Signs -/

/-- The sign with value `1` at `0`. -/
noncomputable def sn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem sn_of_nonneg {x : ℝ} (h : 0 ≤ x) : sn x = 1 := by simp [sn, h]

theorem sn_of_neg {x : ℝ} (h : x < 0) : sn x = -1 := by simp [sn, not_le.2 h]

theorem sn_cases (x : ℝ) : sn x = 1 ∨ sn x = -1 := by
  rcases le_or_gt 0 x with h | h
  · exact Or.inl (sn_of_nonneg h)
  · exact Or.inr (sn_of_neg h)

theorem abs_sn (x : ℝ) : |sn x| = 1 := by
  rcases sn_cases x with h | h <;> rw [h] <;> simp

theorem mul_sn (x : ℝ) : x * sn x = |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [sn_of_nonneg h, abs_of_nonneg h, mul_one]
  · rw [sn_of_neg h, abs_of_neg h]; ring

@[fun_prop]
theorem measurable_sn : Measurable sn := by
  unfold sn
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    measurable_const

theorem sg_cases (e : Bool) : sg e = 1 ∨ sg e = -1 := by cases e <;> simp [sg]

theorem mul_lt_zero_pos {x z : ℝ} (hz : 0 < z) : x * z < 0 ↔ x < 0 :=
  ⟨fun h => by by_contra h'; linarith [mul_nonneg (not_lt.1 h') hz.le],
    fun h => mul_neg_of_neg_of_pos h hz⟩

theorem mul_lt_zero_neg {x z : ℝ} (hz : z < 0) : x * z < 0 ↔ 0 < x :=
  ⟨fun h => by by_contra h'; linarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h') hz.le],
    fun h => mul_neg_of_pos_of_neg h hz⟩

/-! ### Linear forms -/

/-- `∑ b j * sn (w j)`. -/
noncomputable def sig (b w : Fin N → ℝ) : ℝ := lin b fun j => sn (w j)

@[fun_prop]
theorem measurable_lin (b : Fin N → ℝ) : Measurable (lin b) := by
  unfold lin
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)

@[fun_prop]
theorem measurable_sig (b : Fin N → ℝ) : Measurable (sig b) :=
  (measurable_lin b).comp (Measurable.of_eval fun j => measurable_sn.comp (measurable_pi_apply j))

theorem lin_insertNth (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (t : ℝ) (u : Fin m → ℝ) :
    lin b (i.insertNth t u) = b i * t + lin (others b i) u := by
  unfold lin others
  rw [Fin.sum_univ_succAbove _ i]
  simp

theorem sig_insertNth (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (t : ℝ) (u : Fin m → ℝ) :
    sig b (i.insertNth t u) = b i * sn t + sig (others b i) u := by
  unfold sig lin others
  rw [Fin.sum_univ_succAbove _ i]
  simp

theorem lin_half (b e u : Fin N → ℝ) :
    lin b (fun j => (e j + u j) / 2) = (lin b e + lin b u) / 2 := by
  unfold lin
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem lin_flip (b e u : Fin N → ℝ) :
    lin b (fun j => e j * u j) = lin (fun j => b j * e j) u := by
  unfold lin
  exact Finset.sum_congr rfl fun j _ => by ring

theorem lin_neg (b u : Fin N → ℝ) : lin b (fun j => -1 * u j) = -lin b u := by
  unfold lin
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sn_half {ε u : ℝ} (hε : ε = 1 ∨ ε = -1) (h1 : -1 ≤ u) (h2 : u < 1) :
    sn ((ε + u) / 2) = ε := by
  rcases hε with rfl | rfl
  · exact sn_of_nonneg (by linarith)
  · exact sn_of_neg (by linarith)

theorem sig_half (b : Fin N → ℝ) {e u : Fin N → ℝ} (he : ∀ j, e j = 1 ∨ e j = -1)
    (hu : ∀ j, -1 ≤ u j ∧ u j < 1) : sig b (fun j => (e j + u j) / 2) = lin b e := by
  unfold sig lin
  exact Finset.sum_congr rfl fun j _ => by simp only [sn_half (he j) (hu j).1 (hu j).2]

theorem abs_sig_le (c u : Fin N → ℝ) : |sig c u| ≤ ∑ j, |c j| := by
  unfold sig lin
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => by rw [abs_mul, abs_sn, mul_one])

theorem half_insertNth (i : Fin (m + 1)) (x t : ℝ) (e u : Fin m → ℝ) :
    (fun j => ((i.insertNth x e : Fin (m + 1) → ℝ) j + (i.insertNth t u : Fin (m + 1) → ℝ) j) / 2)
      = i.insertNth ((x + t) / 2) fun j => (e j + u j) / 2 := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp

theorem sg_insertNth (i : Fin (m + 1)) (x : Bool) (e : Fin m → Bool) :
    (fun j => sg ((i.insertNth x e : Fin (m + 1) → Bool) j))
      = i.insertNth (sg x) fun j => sg (e j) := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp

/-! ### Sign averages -/

theorem avgSign_congr {F F' : (Fin N → ℝ) → ℝ}
    (h : ∀ ε : Fin N → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) → F ε = F' ε) : avgSign F = avgSign F' := by
  unfold avgSign
  rw [Finset.sum_congr rfl fun e _ => h _ fun j => sg_cases (e j)]

theorem avgSign_add_mul (F F' : (Fin N → ℝ) → ℝ) (c : ℝ) :
    avgSign F + c * avgSign F' = avgSign fun e => F e + c * F' e := by
  simp only [avgSign, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem avgSign_lin (F F' : (Fin N → ℝ) → ℝ) (a : ℝ) :
    avgSign (fun e => a * (F e + F' e)) = a * (avgSign F + avgSign F') := by
  simp only [avgSign, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem avgSign_succ (i : Fin (m + 1)) (F : (Fin (m + 1) → ℝ) → ℝ) :
    avgSign F = (avgSign (fun e => F (i.insertNth 1 e))
      + avgSign fun e => F (i.insertNth (-1) e)) / 2 := by
  unfold avgSign
  rw [← (Fin.insertNthEquiv (fun _ => Bool) i).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.insertNthEquiv_apply, sg_insertNth]
  have h1 : sg true = 1 := by simp [sg]
  have h2 : sg false = -1 := by simp [sg]
  rw [h1, h2, pow_succ]
  ring

/-! ### Measures -/

theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

theorem real_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : α → Prop}
    [DecidablePred p] (hp : MeasurableSet {x | p x}) :
    μ.real {x | p x} = ∫ x, (if p x then (1 : ℝ) else 0) ∂μ := by
  rw [← integral_indicator_one hp]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : p x <;> simp [Set.indicator, h]

theorem integral_ite_const {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : α → Prop}
    [DecidablePred p] (hp : MeasurableSet {x | p x}) (a : ℝ) :
    ∫ x, (if p x then a else 0) ∂μ = a * μ.real {x | p x} := by
  have h : (fun x => if p x then a else 0) = fun x => a * (if p x then (1 : ℝ) else 0) :=
    funext fun x => by split_ifs <;> simp
  rw [h, integral_const_mul, real_eq_integral μ hp]

theorem ae_mem_cube (N : ℕ) : ∀ᵐ u ∂cube N, ∀ j, -1 ≤ u j ∧ u j < 1 := by
  refine ae_all_iff.2 fun l => ?_
  have h1 : ∀ᵐ x ∂unif, -1 ≤ x ∧ x < 1 := by
    have ha : ∀ᵐ x ∂unif, x ∈ Set.Icc (-1 : ℝ) 1 :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
    have hb : ∀ᵐ x ∂unif, x ∉ ({1} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (unif_absolutelyContinuous Real.volume_singleton)
    filter_upwards [ha, hb] with x hx hx1
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  exact (measurePreserving_eval (fun _ : Fin N => unif) l).quasiMeasurePreserving.ae h1

theorem measurable_insertNth (i : Fin (m + 1)) :
    Measurable fun p : ℝ × (Fin m → ℝ) => (i.insertNth p.1 p.2 : Fin (m + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable

/-- Integration over the cube, one coordinate first. -/
theorem integral_cube_succ (i : Fin (m + 1)) {F : (Fin (m + 1) → ℝ) → ℝ}
    (hF : Integrable F (cube (m + 1))) :
    ∫ w, F w ∂cube (m + 1) = ∫ u, ∫ t, F (i.insertNth t u) ∂unif ∂cube m := by
  have mp := MeasurePreserving.symm _
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unif) i)
  have hI : Integrable (fun p : ℝ × (Fin m → ℝ) => F (i.insertNth p.1 p.2))
      (unif.prod (cube m)) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  calc ∫ w, F w ∂cube (m + 1)
      = ∫ p, F (i.insertNth p.1 p.2) ∂(unif.prod (cube m)) := (mp.integral_comp' F).symm
    _ = _ := integral_prod_symm _ hI

/-- Inner integrals over one coordinate are measurable and bounded. -/
theorem param_integral {G : (Fin (m + 1) → ℝ) → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ w, |G w| ≤ C) (i : Fin (m + 1)) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (fun u : Fin m → ℝ => ∫ t, G (i.insertNth (φ t) u) ∂unif) ∧
      ∀ u : Fin m → ℝ, |∫ t, G (i.insertNth (φ t) u) ∂unif| ≤ C := by
  constructor
  · have h : Measurable fun p : (Fin m → ℝ) × ℝ => G (i.insertNth (φ p.2) p.1) :=
      hG.comp ((measurable_insertNth i).comp ((hφ.comp measurable_snd).prodMk measurable_fst))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  · intro u
    have := norm_integral_le_of_norm_le_const (μ := unif)
      (f := fun t => G (i.insertNth (φ t) u)) (C := C)
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hC _)
    simpa using this

theorem mp_signs {e : Fin N → ℝ} (he : ∀ j, e j = 1 ∨ e j = -1) :
    MeasurePreserving (fun (u : Fin N → ℝ) j => e j * u j) (cube N) (cube N) := by
  refine measurePreserving_pi (fun _ => unif) (fun _ => unif) (f := fun j t => e j * t)
    fun j => ?_
  rcases he j with h | h
  · simp only [h, one_mul]
    exact MeasurePreserving.id unif
  · simp only [h, neg_one_mul]
    exact Measure.measurePreserving_neg unif

theorem real_flip {e : Fin N → ℝ} (he : ∀ j, e j = 1 ∨ e j = -1) {s : Set (Fin N → ℝ)}
    (hs : MeasurableSet s) : (cube N).real {u | (fun j => e j * u j) ∈ s} = (cube N).real s :=
  (mp_signs he).measureReal_preimage hs.nullMeasurableSet

theorem real_lt_neg (b : Fin N → ℝ) (x : ℝ) :
    (cube N).real {u | lin b u < -x} = (cube N).real {u | x < lin b u} := by
  have h := real_flip (N := N) (e := fun _ => -1) (fun _ => Or.inr rfl)
    (s := {u | x < lin b u}) (measurableSet_lt measurable_const (measurable_lin b))
  rw [← h]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, lin_neg]
  constructor <;> intro h <;> linarith

theorem real_abs_sub_neg (c : Fin N → ℝ) (x β : ℝ) :
    (cube N).real {u | |x - -lin c u| ≤ β} = (cube N).real {u | |x - lin c u| ≤ β} := by
  have h := real_flip (N := N) (e := fun _ => -1) (fun _ => Or.inr rfl)
    (s := {u | |x - lin c u| ≤ β})
    (measurableSet_le (measurable_abs.comp ((measurable_lin c).const_sub x)) measurable_const)
  rw [← h]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, lin_neg]

/-- A sum of independent uniform variables has no atoms. -/
theorem real_lin_eq (hm : 1 ≤ m) {c : Fin m → ℝ} (hc : ∀ j, 0 < c j) (x : ℝ) :
    (cube m).real {u | lin c u = x} = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h : (cube (k + 1)).real {u | lin c u ∈ ({x} : Set ℝ)} = ∫ y in ({x} : Set ℝ), dens c y :=
    prob_eq_integral_dens hc (measurableSet_singleton x)
  rw [Measure.restrict_eq_zero.2 Real.volume_singleton, integral_zero_measure] at h
  exact h

theorem ae_lin_ne (hm : 1 ≤ m) {c : Fin m → ℝ} (hc : ∀ j, 0 < c j) (x : ℝ) :
    ∀ᵐ u ∂cube m, lin c u ≠ x :=
  measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 (real_lin_eq hm hc x))

theorem real_abs_lt (hm : 1 ≤ m) {c : Fin m → ℝ} (hc : ∀ j, 0 < c j) {a : ℝ} (ha : 0 < a) :
    (cube m).real {u | |lin c u| < a}
      = (cube m).real {u | -a < lin c u} - (cube m).real {u | a < lin c u} := by
  have h1 : {u : Fin m → ℝ | -a < lin c u} = {u | |lin c u| < a} ∪ {u | a ≤ lin c u} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, abs_lt]
    constructor
    · intro h
      by_cases h' : lin c u < a
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (not_lt.1 h')
    · rintro (h | h)
      · exact h.1
      · linarith
  have h2 : {u : Fin m → ℝ | a ≤ lin c u} = {u | a < lin c u} ∪ {u | lin c u = a} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact h.le
      · exact h.ge
  have m1 : MeasurableSet {u : Fin m → ℝ | a ≤ lin c u} :=
    measurableSet_le measurable_const (measurable_lin c)
  have m2 : MeasurableSet {u : Fin m → ℝ | lin c u = a} :=
    measurableSet_eq_fun (measurable_lin c) measurable_const
  have d1 : Disjoint {u : Fin m → ℝ | |lin c u| < a} {u | a ≤ lin c u} :=
    Set.disjoint_left.2 fun u h h' => by
      have h : |lin c u| < a := h
      have h' : a ≤ lin c u := h'
      linarith [(abs_lt.1 h).2]
  have d2 : Disjoint {u : Fin m → ℝ | a < lin c u} {u | lin c u = a} :=
    Set.disjoint_left.2 fun u h h' => by
      have h : a < lin c u := h
      have h' : lin c u = a := h'
      linarith
  rw [h1, measureReal_union d1 m1, h2, measureReal_union d2 m2, real_lin_eq hm hc a]
  ring

/-- The probability that `T + lin c u` has the sign opposite to `x`. -/
theorem real_cross (c : Fin N → ℝ) (T : ℝ) {x : ℝ} :
    (0 < x → (cube N).real {u | (T + lin c u) / 2 * x < 0} = (cube N).real {u | T < lin c u}) ∧
    (x < 0 → (cube N).real {u | (T + lin c u) / 2 * x < 0}
      = (cube N).real {u | -T < lin c u}) := by
  constructor
  · intro hx
    rw [← real_lt_neg]
    congr 1
    ext u
    simp only [Set.mem_ofPred_eq]
    rw [mul_lt_zero_pos hx]
    constructor <;> intro h <;> linarith
  · intro hx
    congr 1
    ext u
    simp only [Set.mem_ofPred_eq]
    rw [mul_lt_zero_neg hx]
    constructor <;> intro h <;> linarith

/-! ### Half of a sign plus half of a uniform variable is uniform -/

theorem integral_unif (h : ℝ → ℝ) : ∫ t, h t ∂unif = 2⁻¹ * ∫ t in (-1 : ℝ)..1, h t := by
  rw [unif, integral_smul_measure, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc]
  simp

theorem unif_half (g : ℝ → ℝ) (hg : Integrable g unif) :
    (∫ t, g ((1 + t) / 2) ∂unif + ∫ t, g ((-1 + t) / 2) ∂unif) / 2 = ∫ t, g t ∂unif := by
  have hg' : Integrable g ((2⁻¹ : ENNReal) • volume.restrict (Set.Icc (-1 : ℝ) 1)) := hg
  have hI : IntegrableOn g (Set.Icc (-1) 1) :=
    (integrable_smul_measure (by simp) (by simp)).1 hg'
  have h1 : IntervalIntegrable g volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2
      (hI.mono_set (Set.Icc_subset_Icc le_rfl (by norm_num)))
  have h2 : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2
      (hI.mono_set (Set.Icc_subset_Icc (by norm_num) le_rfl))
  have e1 : ∀ t : ℝ, (1 + t) / 2 = t / 2 + 1 / 2 := fun t => by ring
  have e2 : ∀ t : ℝ, (-1 + t) / 2 = t / 2 + -1 / 2 := fun t => by ring
  simp only [integral_unif, e1, e2]
  rw [intervalIntegral.integral_comp_div_add g two_ne_zero,
    intervalIntegral.integral_comp_div_add g two_ne_zero,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  norm_num
  ring

/-- If `e` is a vector of fair signs and `u` is uniform on the cube, then `(e + u) / 2` is uniform
on the cube. -/
theorem avgSign_half : ∀ (N : ℕ) (G : (Fin N → ℝ) → ℝ), Measurable G → ∀ C : ℝ,
    (∀ w, |G w| ≤ C) →
    avgSign (fun e => ∫ u, G (fun j => (e j + u j) / 2) ∂cube N) = ∫ w, G w ∂cube N
  | 0, G, _, _, _ => by
    have h : ∀ e u : Fin 0 → ℝ, (fun j => (e j + u j) / 2) = u := fun e u =>
      Subsingleton.elim _ _
    simp only [avgSign, h]
    simp
  | N + 1, G, hG, C, hC => by
    have hGi : Integrable G (cube (N + 1)) := integrable_of_bdd hG hC
    have hP1 := param_integral hG hC 0 (φ := fun t => (1 + t) / 2) (by fun_prop)
    have hP2 := param_integral hG hC 0 (φ := fun t => (-1 + t) / 2) (by fun_prop)
    have hA : ∀ (x : ℝ) (e : Fin N → ℝ),
        ∫ w, G (fun j => ((Fin.insertNth 0 x e : Fin (N + 1) → ℝ) j + w j) / 2) ∂cube (N + 1)
          = ∫ u, ∫ t, G (Fin.insertNth 0 ((x + t) / 2) fun j => (e j + u j) / 2) ∂unif
              ∂cube N := by
      intro x e
      have hi : Integrable (fun w : Fin (N + 1) → ℝ =>
          G (fun j => ((Fin.insertNth 0 x e : Fin (N + 1) → ℝ) j + w j) / 2)) (cube (N + 1)) :=
        integrable_of_bdd (hG.comp (Measurable.of_eval fun j =>
          ((measurable_pi_apply j).const_add _).div_const 2)) fun w => hC _
      rw [integral_cube_succ 0 hi]
      simp only [half_insertNth]
    rw [avgSign_succ 0]
    simp only [hA]
    rw [avgSign_half N _ hP1.1 C hP1.2, avgSign_half N _ hP2.1 C hP2.2,
      integral_cube_succ 0 hGi,
      ← integral_add (integrable_of_bdd hP1.1 hP1.2) (integrable_of_bdd hP2.1 hP2.2),
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    exact unif_half (fun t => G (Fin.insertNth 0 t u)) (integrable_of_bdd
      (hG.comp ((measurable_insertNth 0).comp (measurable_id.prodMk measurable_const)))
      fun t => hC _)

/-! ### Consequences of genericity -/

theorem lin_ne_zero {b : Fin N → ℝ} (hb : Generic b) (ε : Fin N → ℝ)
    (h1 : ∀ j, ε j = 1 ∨ ε j = -1 ∨ ε j = 0) (h2 : ∃ j, ε j ≠ 0) : lin b ε ≠ 0 := by
  classical
  let c : Fin N → ℤ := fun j => if ε j = 1 then 1 else if ε j = -1 then -1 else 0
  have hc : ∀ j, (c j : ℝ) = ε j := by
    intro j
    simp only [c]
    rcases h1 j with h | h | h <;> rw [h] <;> norm_num
  have hc0 : c ≠ 0 := by
    obtain ⟨j, hj⟩ := h2
    intro h0
    apply hj
    rw [← hc j, h0]
    simp
  have h3 := hb.2 c hc0
  intro h
  apply h3
  rw [← h]
  unfold lin
  exact Finset.sum_congr rfl fun j _ => by rw [hc]; ring

theorem lin_others_ne {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1)) {x : ℝ}
    (hx : x = 1 ∨ x = -1 ∨ x = 0) (hx' : x ≠ 0 ∨ 1 ≤ m) (ε : Fin m → ℝ)
    (h : ∀ j, ε j = 1 ∨ ε j = -1) : b i * x + lin (others b i) ε ≠ 0 := by
  rw [← lin_insertNth]
  refine lin_ne_zero hb _ ?_ ?_
  · intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simpa using hx
    · rcases h k with h | h <;> simp [h]
  · rcases hx' with hx' | hm
    · exact ⟨i, by simpa using hx'⟩
    · refine ⟨i.succAbove ⟨0, hm⟩, ?_⟩
      rcases h ⟨0, hm⟩ with h | h <;> simp [h]

theorem others_facts (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1))
    (ε : Fin m → ℝ) (he : ∀ j, ε j = 1 ∨ ε j = -1) :
    lin (others b i) ε ≠ 0 ∧ lin (others b i) ε ≠ b i ∧ lin (others b i) ε ≠ -b i := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have := lin_others_ne hb i (x := 0) (Or.inr (Or.inr rfl)) (Or.inr hm) ε he
    rwa [mul_zero, zero_add] at this
  · exact lin_others_ne hb i (x := -1) (Or.inr (Or.inl rfl)) (Or.inl (by norm_num)) ε he
      (by rw [h]; ring)
  · exact lin_others_ne hb i (x := 1) (Or.inl rfl) (Or.inl one_ne_zero) ε he (by rw [h]; ring)

/-! ### One coordinate -/

theorem unif_real_sandwich {S : Set ℝ} {x y : ℝ} (h1 : Set.Ioo x y ⊆ S)
    (h2 : S ∩ Set.Icc (-1) 1 ⊆ Set.Icc x y) :
    unif.real S = max (min y 1 - max x (-1)) 0 / 2 := by
  have e : volume (S ∩ Set.Icc (-1) 1) = ENNReal.ofReal (min y 1 - max x (-1)) := by
    apply le_antisymm
    · calc volume (S ∩ Set.Icc (-1) 1) ≤ volume (Set.Icc (max x (-1)) (min y 1)) :=
            measure_mono fun t ht => ⟨max_le (h2 ht).1 ht.2.1, le_min (h2 ht).2 ht.2.2⟩
        _ = _ := Real.volume_Icc
    · calc ENNReal.ofReal (min y 1 - max x (-1)) = volume (Set.Ioo (max x (-1)) (min y 1)) :=
            Real.volume_Ioo.symm
        _ ≤ _ := measure_mono fun t ht =>
            show t ∈ S ∩ Set.Icc (-1) 1 from
            ⟨h1 ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩,
              (le_max_right _ _).trans ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
  rw [measureReal_def, unif, smul_apply, Measure.restrict_apply' measurableSet_Icc, e,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- Integration over one coordinate `t`: the two boundary terms and the crossing term. -/
theorem unif_cross {b c τ : ℝ} (hb : 0 < b) (hc : c ≠ 0) (h1 : τ ≠ b) (h2 : τ ≠ -b) :
    ∫ t, (if (b * t + c) * (b * sn t + τ) < 0 then (1 : ℝ) else 0) ∂unif
      = ((if c * (τ - b) < 0 then (1 : ℝ) else 0) + (if c * (τ + b) < 0 then (1 : ℝ) else 0)) / 2
        + (if |c| ≤ b then (-c / b - sn (-c / b)) * sn (b * sn (-c / b) + τ) else 0) / 2 := by
  have hmeas : MeasurableSet {t : ℝ | (b * t + c) * (b * sn t + τ) < 0} :=
    measurableSet_lt (((measurable_id.const_mul b).add_const c).mul
      ((measurable_sn.const_mul b).add_const τ)) measurable_const
  rw [← real_eq_integral unif hmeas]
  set s := -c / b with hs
  have hlt : ∀ t : ℝ, b * t + c < 0 ↔ t < s := fun t => by
    rw [hs, lt_div_iff₀ hb]
    constructor <;> intro h <;> linarith
  have hgt : ∀ t : ℝ, 0 < b * t + c ↔ s < t := fun t => by
    rw [hs, div_lt_iff₀ hb]
    constructor <;> intro h <;> linarith
  have hs_abs : |c| ≤ b ↔ -1 ≤ s ∧ s ≤ 1 := by
    rw [abs_le, hs, le_div_iff₀ hb, div_le_iff₀ hb]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have key : (c < 0 ∧ 0 < s ∧ s ≤ 1 ∧ |c| ≤ b) ∨ (c < 0 ∧ 1 < s ∧ ¬|c| ≤ b) ∨
      (0 < c ∧ -1 ≤ s ∧ s < 0 ∧ |c| ≤ b) ∨ (0 < c ∧ s < -1 ∧ ¬|c| ≤ b) := by
    rcases lt_or_gt_of_ne hc with hc' | hc'
    · have h0 : 0 < s := div_pos (by linarith) hb
      by_cases hcb : |c| ≤ b
      · exact Or.inl ⟨hc', h0, (hs_abs.1 hcb).2, hcb⟩
      · refine Or.inr (Or.inl ⟨hc', ?_, hcb⟩)
        by_contra h
        exact hcb (hs_abs.2 ⟨by linarith, not_lt.1 h⟩)
    · have h0 : s < 0 := div_neg_of_neg_of_pos (by linarith) hb
      by_cases hcb : |c| ≤ b
      · exact Or.inr (Or.inr (Or.inl ⟨hc', (hs_abs.1 hcb).1, h0, hcb⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨hc', ?_, hcb⟩))
        by_contra h
        exact hcb (hs_abs.2 ⟨not_lt.1 h, by linarith⟩)
  rcases lt_trichotomy τ (-b) with hτ | hτ | hτ
  · -- both factors `b * sn t + τ` are negative
    have hz : ∀ t, b * sn t + τ < 0 := fun t => by
      rcases sn_cases t with h | h <;> rw [h] <;> linarith
    have hS : ∀ t, (b * t + c) * (b * sn t + τ) < 0 ↔ s < t := fun t =>
      (mul_lt_zero_neg (hz t)).trans (hgt t)
    have L : unif.real {t : ℝ | (b * t + c) * (b * sn t + τ) < 0}
        = max (min 1 1 - max s (-1)) 0 / 2 :=
      unif_real_sandwich (fun t ht => (hS t).2 ht.1) fun t ht => ⟨((hS t).1 ht.1).le, ht.2.2⟩
    have e1 : c * (τ - b) < 0 ↔ 0 < c := mul_lt_zero_neg (by linarith)
    have e2 : c * (τ + b) < 0 ↔ 0 < c := mul_lt_zero_neg (by linarith)
    rw [L, sn_of_neg (hz s)]
    simp only [e1, e2]
    rcases key with ⟨hc', k1, k2, hcb⟩ | ⟨hc', k1, hcb⟩ | ⟨hc', k1, k2, hcb⟩ | ⟨hc', k1, hcb⟩
    · rw [ite_eq_left hcb, sn_of_nonneg k1.le]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · rw [ite_eq_right hcb]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · rw [ite_eq_left hcb, sn_of_neg k2]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · rw [ite_eq_right hcb]
      simp only [max_def, min_def]
      split_ifs <;> linarith
  · exact absurd hτ h2
  · rcases lt_trichotomy τ b with hτ' | hτ' | hτ'
    · -- the factor is negative for `t < 0` and positive for `0 ≤ t`
      have hS : ∀ t, (b * t + c) * (b * sn t + τ) < 0 ↔ (0 ≤ t ∧ t < s) ∨ (t < 0 ∧ s < t) := by
        intro t
        rcases le_or_gt 0 t with h | h
        · rw [sn_of_nonneg h, mul_lt_zero_pos (z := b * 1 + τ) (by linarith), hlt]
          exact ⟨fun h' => Or.inl ⟨h, h'⟩, fun h' => h'.elim (fun h'' => h''.2)
            fun h'' => absurd h''.1 (not_lt.2 h)⟩
        · rw [sn_of_neg h, mul_lt_zero_neg (z := b * -1 + τ) (by linarith), hgt]
          exact ⟨fun h' => Or.inr ⟨h, h'⟩, fun h' => h'.elim
            (fun h'' => absurd h''.1 (not_le.2 h)) fun h'' => h''.2⟩
      have La : s < 0 → unif.real {t : ℝ | (b * t + c) * (b * sn t + τ) < 0}
          = max (min 0 1 - max s (-1)) 0 / 2 := fun hs0 =>
        unif_real_sandwich (fun t ht => (hS t).2 (Or.inr ⟨ht.2, ht.1⟩)) fun t ht => by
          rcases (hS t).1 ht.1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> refine ⟨?_, ?_⟩ <;> linarith
      have Lb : 0 < s → unif.real {t : ℝ | (b * t + c) * (b * sn t + τ) < 0}
          = max (min s 1 - max 0 (-1)) 0 / 2 := fun hs0 =>
        unif_real_sandwich (fun t ht => (hS t).2 (Or.inl ⟨ht.1.le, ht.2⟩)) fun t ht => by
          rcases (hS t).1 ht.1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> refine ⟨?_, ?_⟩ <;> linarith
      have e1 : c * (τ - b) < 0 ↔ 0 < c := mul_lt_zero_neg (by linarith)
      have e2 : c * (τ + b) < 0 ↔ c < 0 := mul_lt_zero_pos (by linarith)
      simp only [e1, e2]
      rcases key with ⟨hc', k1, k2, hcb⟩ | ⟨hc', k1, hcb⟩ | ⟨hc', k1, k2, hcb⟩ | ⟨hc', k1, hcb⟩
      · rw [Lb k1, ite_eq_left hcb, sn_of_nonneg k1.le,
          sn_of_nonneg (by linarith : (0 : ℝ) ≤ b * 1 + τ)]
        simp only [max_def, min_def]
        split_ifs <;> linarith
      · rw [Lb (by linarith), ite_eq_right hcb]
        simp only [max_def, min_def]
        split_ifs <;> linarith
      · rw [La k2, ite_eq_left hcb, sn_of_neg k2, sn_of_neg (by linarith : b * -1 + τ < 0)]
        simp only [max_def, min_def]
        split_ifs <;> linarith
      · rw [La (by linarith), ite_eq_right hcb]
        simp only [max_def, min_def]
        split_ifs <;> linarith
    · exact absurd hτ' h1
    · -- both factors are positive
      have hz : ∀ t, 0 < b * sn t + τ := fun t => by
        rcases sn_cases t with h | h <;> rw [h] <;> linarith
      have hS : ∀ t, (b * t + c) * (b * sn t + τ) < 0 ↔ t < s := fun t =>
        (mul_lt_zero_pos (hz t)).trans (hlt t)
      have L : unif.real {t : ℝ | (b * t + c) * (b * sn t + τ) < 0}
          = max (min s 1 - max (-1) (-1)) 0 / 2 :=
        unif_real_sandwich (fun t ht => (hS t).2 ht.2) fun t ht => ⟨ht.2.1, ((hS t).1 ht.1).le⟩
      have e1 : c * (τ - b) < 0 ↔ c < 0 := mul_lt_zero_pos (by linarith)
      have e2 : c * (τ + b) < 0 ↔ c < 0 := mul_lt_zero_pos (by linarith)
      rw [L, sn_of_nonneg (hz s).le]
      simp only [e1, e2]
      rcases key with ⟨hc', k1, k2, hcb⟩ | ⟨hc', k1, hcb⟩ | ⟨hc', k1, k2, hcb⟩ | ⟨hc', k1, hcb⟩
      · rw [ite_eq_left hcb, sn_of_nonneg k1.le]
        simp only [max_def, min_def]
        split_ifs <;> linarith
      · rw [ite_eq_right hcb]
        simp only [max_def, min_def]
        split_ifs <;> linarith
      · rw [ite_eq_left hcb, sn_of_neg k2]
        simp only [max_def, min_def]
        split_ifs <;> linarith
      · rw [ite_eq_right hcb]
        simp only [max_def, min_def]
        split_ifs <;> linarith

/-! ### The probability that `lin b w` and `sig b w` have opposite signs -/

/-- Indicator that `lin b w` and `sig b w` have opposite signs. -/
noncomputable def crossInd (b w : Fin N → ℝ) : ℝ := if lin b w * sig b w < 0 then 1 else 0

theorem measurable_crossInd (b : Fin N → ℝ) : Measurable (crossInd b) := by
  unfold crossInd
  exact Measurable.ite (measurableSet_lt ((measurable_lin b).mul (measurable_sig b))
    measurable_const) measurable_const measurable_const

theorem abs_crossInd_le (b : Fin N → ℝ) (w : Fin N → ℝ) : |crossInd b w| ≤ 1 := by
  unfold crossInd
  split_ifs <;> simp

theorem exceed_eq {b : Fin N → ℝ}
    (hS : ∀ e : Fin N → ℝ, (∀ j, e j = 1 ∨ e j = -1) → lin b e ≠ 0) :
    exceed b = ∫ w, crossInd b w ∂cube N := by
  rw [← avgSign_half N _ (measurable_crossInd b) 1 (abs_crossInd_le b)]
  unfold exceed
  refine avgSign_congr fun ε he => ?_
  have hae : (fun u : Fin N → ℝ => crossInd b fun j => (ε j + u j) / 2) =ᵐ[cube N]
      fun u => if (lin b ε + lin b u) / 2 * lin b ε < 0 then (1 : ℝ) else 0 := by
    filter_upwards [ae_mem_cube N] with u hu
    simp only [crossInd, lin_half, sig_half b he hu]
  have hms : MeasurableSet {u : Fin N → ℝ | (lin b ε + lin b u) / 2 * lin b ε < 0} :=
    measurableSet_lt ((((measurable_lin b).const_add _).div_const 2).mul_const _)
      measurable_const
  rw [integral_congr_ae hae, ← real_eq_integral (cube N) hms]
  rcases lt_or_gt_of_ne (hS ε he) with h | h
  · rw [(real_cross b (lin b ε)).2 h, abs_of_neg h]
  · rw [(real_cross b (lin b ε)).1 h, abs_of_pos h]

/-! ### The boundary terms -/

/-- The boundary terms of the integration over one coordinate with magnitude `β`. -/
noncomputable def bt (c : Fin N → ℝ) (β : ℝ) (w : Fin N → ℝ) : ℝ :=
  ((if lin c w * (sig c w - β) < 0 then 1 else 0)
    + (if lin c w * (sig c w + β) < 0 then 1 else 0)) / 2

theorem measurable_bt (c : Fin N → ℝ) (β : ℝ) : Measurable (bt c β) := by
  unfold bt
  exact ((Measurable.ite (measurableSet_lt ((measurable_lin c).mul
      ((measurable_sig c).sub_const β)) measurable_const) measurable_const measurable_const).add
    (Measurable.ite (measurableSet_lt ((measurable_lin c).mul
      ((measurable_sig c).add_const β)) measurable_const) measurable_const
      measurable_const)).div_const 2

theorem abs_bt_le (c : Fin N → ℝ) (β : ℝ) (w : Fin N → ℝ) : |bt c β w| ≤ 1 := by
  unfold bt
  rw [abs_le]
  constructor <;> split_ifs <;> norm_num

theorem integral_bt (hm : 1 ≤ m) {c : Fin m → ℝ} (hc : ∀ j, 0 < c j) {β : ℝ} (hβ : 0 < β)
    (h0 : ∀ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) →
      lin c ε ≠ 0 ∧ lin c ε ≠ β ∧ lin c ε ≠ -β) :
    ∫ w, bt c β w ∂cube m
      = exceed c
        + 1 / 2 * avgSign fun e => if |lin c e| < β then PC (fun j => c j * e j) else 0 := by
  rw [← avgSign_half m _ (measurable_bt c β) 1 (abs_bt_le c β)]
  unfold exceed
  rw [avgSign_add_mul]
  refine avgSign_congr fun ε he => ?_
  obtain ⟨hT0, hT1, hT2⟩ := h0 ε he
  have hae : (fun u : Fin m → ℝ => bt c β fun j => (ε j + u j) / 2) =ᵐ[cube m]
      fun u => ((if (lin c ε + lin c u) / 2 * (lin c ε - β) < 0 then (1 : ℝ) else 0)
        + (if (lin c ε + lin c u) / 2 * (lin c ε + β) < 0 then (1 : ℝ) else 0)) / 2 := by
    filter_upwards [ae_mem_cube m] with u hu
    simp only [bt, lin_half, sig_half c he hu]
  have hms : ∀ x : ℝ, MeasurableSet {u : Fin m → ℝ | (lin c ε + lin c u) / 2 * x < 0} :=
    fun x => measurableSet_lt ((((measurable_lin c).const_add _).div_const 2).mul_const _)
      measurable_const
  have hi : ∀ x : ℝ, Integrable
      (fun u : Fin m → ℝ => if (lin c ε + lin c u) / 2 * x < 0 then (1 : ℝ) else 0) (cube m) :=
    fun x => integrable_of_bdd (Measurable.ite (hms x) measurable_const measurable_const)
      (C := 1) fun u => by split_ifs <;> simp
  rw [integral_congr_ae hae, integral_div, integral_add (hi _) (hi _),
    ← real_eq_integral _ (hms _), ← real_eq_integral _ (hms _)]
  have rc1 := real_cross c (lin c ε) (x := lin c ε - β)
  have rc2 := real_cross c (lin c ε) (x := lin c ε + β)
  have hPC : PC (fun j => c j * ε j) = (cube m).real {u | -|lin c ε| < lin c u}
      - (cube m).real {u | |lin c ε| < lin c u} := by
    rw [← real_abs_lt hm hc (abs_pos.2 hT0),
      ← real_flip he (s := {u : Fin m → ℝ | |lin c u| < |lin c ε|})
        (measurableSet_lt (measurable_abs.comp (measurable_lin c)) measurable_const)]
    unfold PC
    congr 1
    ext u
    have hsum : (∑ j, c j * ε j) = lin c ε := rfl
    simp only [Set.mem_ofPred_eq, hsum, lin_flip]
  rcases lt_trichotomy (lin c ε) (-β) with h | h | h
  · rw [rc1.2 (by linarith), rc2.2 (by linarith),
      ite_eq_right (fun h' => by linarith [(abs_lt.1 h').1]), abs_of_neg (by linarith)]
    ring
  · exact absurd h hT2
  · rcases lt_trichotomy (lin c ε) β with h' | h' | h'
    · rw [rc1.2 (by linarith), rc2.1 (by linarith), ite_eq_left (abs_lt.2 ⟨h, h'⟩), hPC]
      rcases lt_or_gt_of_ne hT0 with h0 | h0
      · rw [abs_of_neg h0, neg_neg]
        ring
      · rw [abs_of_pos h0]
        ring
    · exact absurd h' hT1
    · rw [rc1.1 (by linarith), rc2.1 (by linarith),
        ite_eq_right (fun h'' => by linarith [(abs_lt.1 h'').2]), abs_of_pos (by linarith)]
      ring

/-! ### The crossing term and the slice -/

/-- The weight of the `i`-th coordinate on the slice. -/
noncomputable def psi (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (w : Fin (m + 1) → ℝ) : ℝ :=
  (w i - sn (w i)) * sn (sig b w)

theorem measurable_psi (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : Measurable (psi b i) := by
  unfold psi
  exact ((measurable_pi_apply i).sub (measurable_sn.comp (measurable_pi_apply i))).mul
    (measurable_sn.comp (measurable_sig b))

theorem psi_bound (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) {w : Fin (m + 1) → ℝ}
    (hw : |w i| ≤ 1) : |psi b i w| ≤ 2 := by
  rw [psi, abs_mul, abs_sn, mul_one]
  rcases sn_cases (w i) with h | h <;> rw [h, abs_le] <;> constructor <;>
    linarith [(abs_le.1 hw).1, (abs_le.1 hw).2]

theorem sum_psi (b w : Fin (m + 1) → ℝ) (hw : lin b w = 0) :
    ∑ i, b i * psi b i w = -|sig b w| := by
  have h : ∑ i, b i * psi b i w = (lin b w - sig b w) * sn (sig b w) := by
    simp only [psi]
    generalize sn (sig b w) = σ
    simp only [sig, lin]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, hw, zero_sub, neg_mul, mul_sn]

/-- The crossing term of the integration over the `i`-th coordinate. -/
noncomputable def jt (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (u : Fin m → ℝ) : ℝ :=
  (if |lin (others b i) u| ≤ b i then
    (-(lin (others b i) u) / b i - sn (-(lin (others b i) u) / b i))
      * sn (b i * sn (-(lin (others b i) u) / b i) + sig (others b i) u) else 0) / 2

theorem cross_succ (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1)) :
    ∫ w, crossInd b w ∂cube (m + 1)
      = ∫ w, bt (others b i) (b i) w ∂cube m + b i * slice b (psi b i) i := by
  have hbi : 0 < b i := hb.1 i
  have hP := param_integral (measurable_crossInd b) (abs_crossInd_le b) i (φ := id) measurable_id
  have hFint : Integrable (fun u : Fin m → ℝ => ∫ t, crossInd b (i.insertNth t u) ∂unif)
      (cube m) := integrable_of_bdd hP.1 hP.2
  have hBT : Integrable (bt (others b i) (b i)) (cube m) :=
    integrable_of_bdd (measurable_bt _ _) (abs_bt_le _ _)
  have hae : (fun u : Fin m → ℝ => ∫ t, crossInd b (i.insertNth t u) ∂unif) =ᵐ[cube m]
      fun u => bt (others b i) (b i) u + jt b i u := by
    filter_upwards [ae_lin_ne hm (c := others b i) (fun j => hb.1 _) 0] with u hu
    have h1 := (others_facts hm hb i (fun j => sn (u j)) fun j => sn_cases _).2
    have h2 : sig (others b i) u ≠ b i := h1.1
    have h3 : sig (others b i) u ≠ -b i := h1.2
    simp only [crossInd, lin_insertNth, sig_insertNth, bt, jt]
    exact unif_cross hbi hu h2 h3
  have hJT : Integrable (jt b i) (cube m) := by
    refine (hFint.sub hBT).congr ?_
    filter_upwards [hae] with u hu
    have hu' : (∫ t, crossInd b (i.insertNth t u) ∂unif)
        = bt (others b i) (b i) u + jt b i u := hu
    show (∫ t, crossInd b (i.insertNth t u) ∂unif) - bt (others b i) (b i) u = jt b i u
    linarith
  have hA : MeasurableSet {u : Fin m → ℝ | |lin (others b i) u| ≤ b i} :=
    measurableSet_le (measurable_abs.comp (measurable_lin _)) measurable_const
  have hpt : ∀ u, jt b i u = ({u : Fin m → ℝ | |lin (others b i) u| ≤ b i}.indicator
      (fun u => psi b i (i.insertNth (-(lin (others b i) u) / b i) u)) u) / 2 := by
    intro u
    rw [Set.indicator_apply]
    by_cases h : |lin (others b i) u| ≤ b i
    · rw [ite_eq_left (show u ∈ {u : Fin m → ℝ | |lin (others b i) u| ≤ b i} from h)]
      simp only [jt, ite_eq_left h, psi, Fin.insertNth_apply_same, sig_insertNth]
    · rw [ite_eq_right (show u ∉ {u : Fin m → ℝ | |lin (others b i) u| ≤ b i} from h)]
      simp only [jt, ite_eq_right h]
  rw [integral_cube_succ i (integrable_of_bdd (measurable_crossInd b) (abs_crossInd_le b)),
    integral_congr_ae hae, integral_add hBT hJT]
  congr 1
  simp only [slice]
  rw [integral_congr_ae (ae_of_all _ hpt), integral_div, integral_indicator hA]
  have := hbi.ne'
  field_simp

theorem sum_slice (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) :
    ∑ i, b i * slice b (psi b i) i = -slice b (fun w => |sig b w|) 0 := by
  have h1 : ∀ i, slice b (psi b i) i = slice b (psi b i) 0 := fun i =>
    slice_eq hm hb (measurable_psi b i) ⟨2, fun u hu => psi_bound b i (hu i)⟩ i 0
  have hA : MeasurableSet {u : Fin m → ℝ | |lin (others b 0) u| ≤ b 0} :=
    measurableSet_le (measurable_abs.comp (measurable_lin _)) measurable_const
  have hg : Measurable fun u : Fin m → ℝ =>
      (Fin.insertNth 0 (-(lin (others b 0) u) / b 0) u : Fin (m + 1) → ℝ) :=
    (measurable_insertNth 0).comp ((((measurable_lin _).neg).div_const _).prodMk measurable_id)
  have hInt : ∀ i, IntegrableOn
      (fun u : Fin m → ℝ => psi b i (Fin.insertNth 0 (-(lin (others b 0) u) / b 0) u))
      {u : Fin m → ℝ | |lin (others b 0) u| ≤ b 0} (cube m) := by
    intro i
    refine Integrable.of_bound ((measurable_psi b i).comp hg).aestronglyMeasurable 2 ?_
    refine (ae_restrict_iff' hA).2 ?_
    filter_upwards [ae_mem_cube m] with u hu huA
    rw [Real.norm_eq_abs]
    refine psi_bound b i ?_
    rcases Fin.eq_self_or_eq_succAbove 0 i with rfl | ⟨k, rfl⟩
    · rw [Fin.insertNth_apply_same, abs_div, abs_neg, abs_of_pos (hb 0), div_le_one (hb 0)]
      exact huA
    · rw [Fin.insertNth_apply_succAbove]
      exact abs_le.2 ⟨(hu k).1, (hu k).2.le⟩
  have hpt : ∀ u : Fin m → ℝ,
      ∑ i, b i * psi b i (Fin.insertNth 0 (-(lin (others b 0) u) / b 0) u)
        = -|sig b (Fin.insertNth 0 (-(lin (others b 0) u) / b 0) u)| := fun u =>
    sum_psi b _ (by
      rw [lin_insertNth, mul_div_assoc', mul_div_cancel_left₀ _ (hb 0).ne']
      ring)
  simp only [h1]
  simp only [slice]
  rw [← neg_div, ← integral_neg]
  simp only [← hpt]
  rw [integral_finsetSum _ fun i _ => (hInt i).const_mul (b i), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  ring

/-! ### The slice term as a sign average -/

/-- The integrand of `slice b |sig b| 0`, extended by `0`. -/
noncomputable def sl (c : Fin N → ℝ) (β : ℝ) (u : Fin N → ℝ) : ℝ :=
  if |lin c u| ≤ β then |β * sn (-(lin c u) / β) + sig c u| else 0

theorem measurable_sl (c : Fin N → ℝ) (β : ℝ) : Measurable (sl c β) := by
  unfold sl
  exact Measurable.ite (measurableSet_le (measurable_abs.comp (measurable_lin c)) measurable_const)
    (measurable_abs.comp (((measurable_sn.comp ((measurable_lin c).neg.div_const β)).const_mul
      β).add (measurable_sig c))) measurable_const

theorem abs_sl_le (c : Fin N → ℝ) {β : ℝ} (hβ : 0 < β) (u : Fin N → ℝ) :
    |sl c β u| ≤ β + ∑ j, |c j| := by
  unfold sl
  split_ifs
  · rw [abs_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_sig_le c u))
    rw [abs_mul, abs_sn, mul_one, abs_of_pos hβ]
  · rw [abs_zero]
    exact add_nonneg hβ.le (Finset.sum_nonneg fun j _ => abs_nonneg _)

theorem slice_pt {β T R : ℝ} (hβ : 0 < β) (hy : T + R ≠ 0) :
    (if |(T + R) / 2| ≤ β then |β * sn (-((T + R) / 2) / β) + T| else 0)
      = (if |β * 1 + T - -R| ≤ β then |β * 1 + T| else 0)
        + (if |β * -1 + T - -R| ≤ β then |β * -1 + T| else 0) := by
  rcases lt_or_gt_of_ne hy with h | h
  · have hs : sn (-((T + R) / 2) / β) = 1 := sn_of_nonneg (div_nonneg (by linarith) hβ.le)
    have n2 : ¬|β * -1 + T - -R| ≤ β := fun h' => by linarith [(abs_le.1 h').1]
    rw [hs, ite_eq_right n2, add_zero]
    by_cases h1 : |(T + R) / 2| ≤ β
    · rw [ite_eq_left h1, ite_eq_left (abs_le.2 ⟨by linarith [(abs_le.1 h1).1], by linarith⟩)]
    · rw [ite_eq_right h1, ite_eq_right fun h' =>
        h1 (abs_le.2 ⟨by linarith [(abs_le.1 h').1], by linarith⟩)]
  · have hs : sn (-((T + R) / 2) / β) = -1 :=
      sn_of_neg (div_neg_of_neg_of_pos (by linarith) hβ)
    have n1 : ¬|β * 1 + T - -R| ≤ β := fun h' => by linarith [(abs_le.1 h').2]
    rw [hs, ite_eq_right n1, zero_add]
    by_cases h1 : |(T + R) / 2| ≤ β
    · rw [ite_eq_left h1, ite_eq_left (abs_le.2 ⟨by linarith, by linarith [(abs_le.1 h1).2]⟩)]
    · rw [ite_eq_right h1, ite_eq_right fun h' =>
        h1 (abs_le.2 ⟨by linarith, by linarith [(abs_le.1 h').2]⟩)]

theorem arith_aux {β a1 a2 p1 p2 : ℝ} (hβ : 0 < β) :
    a1 * p1 + a2 * p2 = 2 * β * (a1 * (p1 / (2 * β)) + a2 * (p2 / (2 * β))) := by
  field_simp

theorem slice_abs (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) :
    slice b (fun w => |sig b w|) 0 = 2 * avgSign fun e => |lin b e| * dens b (lin b e) := by
  have hβ : 0 < b 0 := hb 0
  have hc : ∀ j, 0 < others b 0 j := fun j => hb _
  have hA : MeasurableSet {u : Fin m → ℝ | |lin (others b 0) u| ≤ b 0} :=
    measurableSet_le (measurable_abs.comp (measurable_lin _)) measurable_const
  have h1 : ∫ u in {u : Fin m → ℝ | |lin (others b 0) u| ≤ b 0},
        |sig b (Fin.insertNth 0 (-(lin (others b 0) u) / b 0) u)| ∂cube m
      = ∫ u, sl (others b 0) (b 0) u ∂cube m := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    rw [Set.indicator_apply]
    by_cases h : |lin (others b 0) u| ≤ b 0
    · rw [ite_eq_left (show u ∈ {u : Fin m → ℝ | |lin (others b 0) u| ≤ b 0} from h), sl, ite_eq_left h,
        sig_insertNth]
    · rw [ite_eq_right (show u ∉ {u : Fin m → ℝ | |lin (others b 0) u| ≤ b 0} from h), sl, ite_eq_right h]
  have hper : ∀ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) →
      ∫ u, sl (others b 0) (b 0) (fun j => (ε j + u j) / 2) ∂cube m
        = 2 * b 0 * (|lin b (Fin.insertNth 0 1 ε)| * dens b (lin b (Fin.insertNth 0 1 ε))
            + |lin b (Fin.insertNth 0 (-1) ε)| * dens b (lin b (Fin.insertNth 0 (-1) ε))) := by
    intro ε he
    have hae : (fun u : Fin m → ℝ => sl (others b 0) (b 0) fun j => (ε j + u j) / 2)
        =ᵐ[cube m] fun u =>
          (if |b 0 * 1 + lin (others b 0) ε - -lin (others b 0) u| ≤ b 0 then
              |b 0 * 1 + lin (others b 0) ε| else 0)
            + (if |b 0 * -1 + lin (others b 0) ε - -lin (others b 0) u| ≤ b 0 then
              |b 0 * -1 + lin (others b 0) ε| else 0) := by
      filter_upwards [ae_mem_cube m, ae_lin_ne hm hc (-(lin (others b 0) ε))] with u hu hne
      simp only [sl, lin_half, sig_half _ he hu]
      exact slice_pt hβ fun h => hne (by linarith)
    have hms : ∀ x : ℝ, MeasurableSet {u : Fin m → ℝ | |x - -lin (others b 0) u| ≤ b 0} :=
      fun x => measurableSet_le (measurable_abs.comp ((measurable_lin _).neg.const_sub x))
        measurable_const
    have hi : ∀ x a : ℝ, Integrable
        (fun u : Fin m → ℝ => if |x - -lin (others b 0) u| ≤ b 0 then |a| else 0) (cube m) :=
      fun x a => integrable_of_bdd (Measurable.ite (hms x) measurable_const measurable_const)
        (C := |a|) fun u => by split_ifs <;> simp
    rw [integral_congr_ae hae, integral_add (hi _ _) (hi _ _), integral_ite_const _ (hms _),
      integral_ite_const _ (hms _), real_abs_sub_neg, real_abs_sub_neg]
    simp only [lin_insertNth, dens]
    exact arith_aux hβ
  simp only [slice]
  rw [h1, ← avgSign_half m _ (measurable_sl _ _) _ (abs_sl_le _ hβ),
    avgSign_succ 0 (fun e => |lin b e| * dens b (lin b e)), avgSign_congr hper, avgSign_lin,
    mul_div_cancel_left₀ _ (mul_pos two_pos hβ).ne']
  ring

end Shepp.ContinuousModel

namespace Shepp

variable {m N : ℕ}

theorem Fc_eq (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) :
    Fc b = 4 * avgSign (fun e => |lin b e| * dens b (lin b e))
      + 2 * ((m + 1) * exceed b - ∑ i, exceed (others b i)) := by
  have hS : ∀ e : Fin (m + 1) → ℝ, (∀ j, e j = 1 ∨ e j = -1) → lin b e ≠ 0 := fun e he =>
    ContinuousModel.lin_ne_zero hb e (fun j => (he j).elim Or.inl fun h => Or.inr (Or.inl h))
      ⟨0, by rcases he 0 with h | h <;> rw [h] <;> norm_num⟩
  have key : ∀ i, exceed b = exceed (others b i)
      + 1 / 2 * (avgSign fun e =>
          if |lin (others b i) e| < b i then PC (fun j => others b i j * e j) else 0)
      + b i * slice b (ContinuousModel.psi b i) i := fun i => by
    rw [ContinuousModel.exceed_eq hS, ContinuousModel.cross_succ hm hb i,
      ContinuousModel.integral_bt hm (c := others b i) (fun j => hb.1 _) (hb.1 i)
        (ContinuousModel.others_facts hm hb i)]
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) => key i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ContinuousModel.sum_slice hm hb.1,
    ContinuousModel.slice_abs hm hb.1] at hsum
  have hFc : Fc b = ∑ i, avgSign fun e =>
      if |lin (others b i) e| < b i then PC (fun j => others b i j * e j) else 0 := rfl
  rw [hFc]
  push_cast at hsum
  linarith

end Shepp
