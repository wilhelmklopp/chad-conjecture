import Shepp.Ceiling.Basic
import Shepp.Ceiling.Descartes
import Shepp.Upper
import Shepp.Records
import Shepp.Measurability

/-! # From random polynomials to fixed magnitudes -/

open MeasureTheory Finset
namespace Shepp

variable {m N : ℕ}

namespace Reduction

variable {n : ℕ}

/-- No nontrivial integer linear relation between the entries. -/
def NoRel (a : Fin N → ℝ) : Prop := ∀ c : Fin N → ℤ, c ≠ 0 → ∑ j, (c j : ℝ) * a j ≠ 0

/-- `NoRel` is kept by permutations and nonzero integer factors. -/
theorem NoRel.comp {a : Fin N → ℝ} (ha : NoRel a) (ε : Fin N → ℤ) (hε : ∀ j, ε j ≠ 0)
    (π : Equiv.Perm (Fin N)) : NoRel fun j => (ε j : ℝ) * a (π j) := by
  intro c hc
  have h1 : (fun i => c (π.symm i) * ε (π.symm i)) ≠ 0 := by
    intro h
    apply hc
    funext j
    have h2 := congrFun h (π j)
    simp only [Equiv.symm_apply_apply, Pi.zero_apply] at h2
    exact (mul_eq_zero.mp h2).resolve_right (hε j)
  have h3 := ha _ h1
  rw [← Equiv.sum_comp π] at h3
  convert h3 using 2 with j
  simp only [Equiv.symm_apply_apply]
  push_cast
  ring

theorem NoRel.alt {a : Fin (n + 1) → ℝ} (ha : NoRel a) : NoRel (alt a) := by
  have h := ha.comp (fun l => (-1) ^ (l : ℕ)) (fun l => pow_ne_zero _ (by norm_num)) 1
  convert h using 2 with l
  simp [Shepp.alt]

theorem NoRel.rev {a : Fin (n + 1) → ℝ} (ha : NoRel a) : NoRel fun l => a (Fin.rev l) := by
  have h := ha.comp (fun _ => 1) (fun _ => one_ne_zero) Fin.revPerm
  convert h using 2 with l
  simp

theorem NoRel.abs {a : Fin N → ℝ} (ha : NoRel a) : NoRel fun l => |a l| := by
  classical
  have h := ha.comp (fun l => if a l < 0 then -1 else 1) (fun l => by split_ifs <;> norm_num) 1
  convert h using 2 with l
  by_cases hl : a l < 0
  · simp [hl, abs_of_neg hl]
  · simp [hl, abs_of_nonneg (not_lt.mp hl)]

theorem NoRel.ne_zero {a : Fin N → ℝ} (ha : NoRel a) (j : Fin N) : a j ≠ 0 := by
  classical
  have h := ha (Pi.single j 1) (by simp)
  intro h0
  apply h
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i = j
  · subst hi; rw [h0, mul_zero]
  · simp [hi]

theorem NoRel.sum_ne_zero {a : Fin (n + 1) → ℝ} (ha : NoRel a) : ∑ j, a j ≠ 0 := by
  have h := ha (fun _ => 1) (fun h => one_ne_zero (congrFun h 0))
  simpa using h

theorem NoRel.pos_ne_zero {a : Fin (n + 1) → ℝ} (ha : NoRel a) (k : ℕ) (hk : 1 ≤ k) :
    pos a k ≠ 0 := by
  have h := ha (fun j => ((k - (j : ℕ) : ℕ) : ℤ)) (fun h => by
    have := congrFun h 0
    simp at this
    omega)
  intro h0
  apply h
  rw [← h0]
  unfold pos
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_natCast, mul_comm]

theorem NoRel.generic_abs {a : Fin N → ℝ} (ha : NoRel a) : Generic fun l => |a l| :=
  ⟨fun j => abs_pos.mpr (ha.ne_zero j), ha.abs⟩

/-! ### Counting zeros -/

theorem ncard_Ioo_le {a : Fin (n + 1) → ℝ} (ha : NoRel a) :
    (realZeros a ∩ Set.Ioo 0 1).ncard ≤ passages a :=
  zeros_le_passages a (fun k hk _ => ha.pos_ne_zero k hk) ha.sum_ne_zero

theorem ncard_Ioi_le {a : Fin (n + 1) → ℝ} (ha : NoRel a) :
    (realZeros a ∩ Set.Ioi 1).ncard ≤ passages fun l => a (Fin.rev l) := by
  refine le_trans ?_ (ncard_Ioo_le ha.rev)
  refine Set.ncard_le_ncard_of_injOn (fun x => x⁻¹) ?_ (fun x _ y _ h => inv_injective h)
    ((realZeros_finite _ 0 (ha.rev.ne_zero 0)).subset Set.inter_subset_left)
  intro x hx
  have hx1 : (1 : ℝ) < x := hx.2
  have hx0 : 0 < x := one_pos.trans hx1
  exact ⟨inv_mem_realZeros_rev a x hx0.ne' hx.1, inv_pos.mpr hx0, inv_lt_one_of_one_lt₀ hx1⟩

theorem one_notMem {a : Fin (n + 1) → ℝ} (ha : NoRel a) : (1 : ℝ) ∉ realZeros a := by
  intro h
  apply ha.sum_ne_zero
  have h' : ∑ l : Fin (n + 1), a l * (1 : ℝ) ^ (l : ℕ) = 0 := h
  simpa using h'

/-- All real zeros, by the four intervals `(0, 1)`, `(1, ∞)`, `(-1, 0)`, `(-∞, -1)`. -/
theorem ncard_le {a : Fin (n + 1) → ℝ} (ha : NoRel a) :
    (realZeros a).ncard ≤ passages a + passages (fun l => a (Fin.rev l)) + passages (alt a)
      + passages (fun l => alt a (Fin.rev l)) := by
  have hfin := realZeros_finite a 0 (ha.ne_zero 0)
  have h1 := ncard_Ioo_le ha
  have h2 := ncard_Ioi_le ha
  have h3 := ncard_Ioo_le ha.alt
  have h4 := ncard_Ioi_le ha.alt
  rw [ncard_realZeros_alt] at h3 h4
  have hcover : realZeros a ⊆ (realZeros a ∩ Set.Ioo 0 1) ∪ (realZeros a ∩ Set.Ioi 1)
      ∪ (realZeros a ∩ {x | -x ∈ Set.Ioo (0 : ℝ) 1}) ∪ (realZeros a ∩ {x | -x ∈ Set.Ioi (1 : ℝ)}) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply ha.ne_zero 0
      have h : ∑ l : Fin (n + 1), a l * (0 : ℝ) ^ (l : ℕ) = 0 := hx
      rw [Fin.sum_univ_succ] at h
      simpa using h
    have hx1 : x ≠ 1 := by
      rintro rfl
      exact one_notMem ha hx
    have hx2 : -x ≠ 1 := by
      intro h
      apply one_notMem ha.alt
      rw [mem_realZeros_alt, ← h, neg_neg]
      exact hx
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, Set.mem_ofPred_eq, hx,
      true_and]
    rcases lt_or_gt_of_ne hx0 with h | h
    · rcases lt_or_gt_of_ne hx2 with h' | h'
      · exact Or.inl (Or.inr ⟨by linarith, h'⟩)
      · exact Or.inr h'
    · rcases lt_or_gt_of_ne hx1 with h' | h'
      · exact Or.inl (Or.inl (Or.inl ⟨h, h'⟩))
      · exact Or.inl (Or.inl (Or.inr h'))
  have h5 := Set.ncard_le_ncard hcover (hfin.subset (by
    intro x hx
    rcases hx with ((hx | hx) | hx) | hx <;> exact hx.1))
  have u1 := Set.ncard_union_le ((realZeros a ∩ Set.Ioo 0 1) ∪ (realZeros a ∩ Set.Ioi 1)
    ∪ (realZeros a ∩ {x | -x ∈ Set.Ioo (0 : ℝ) 1})) (realZeros a ∩ {x | -x ∈ Set.Ioi (1 : ℝ)})
  have u2 := Set.ncard_union_le ((realZeros a ∩ Set.Ioo 0 1) ∪ (realZeros a ∩ Set.Ioi 1))
    (realZeros a ∩ {x | -x ∈ Set.Ioo (0 : ℝ) 1})
  have u3 := Set.ncard_union_le (realZeros a ∩ Set.Ioo 0 1) (realZeros a ∩ Set.Ioi 1)
  omega

/-! ### The mean over signs only depends on the magnitudes -/

/-- Reversing a fixed set of signs. -/
def flipE (s : Fin N → Bool) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun e := fun j => xor (e j) (s j)
  invFun e := fun j => xor (e j) (s j)
  left_inv e := by funext j; simp
  right_inv e := by funext j; simp

theorem avgSign_abs (F : (Fin N → ℝ) → ℝ) (a : Fin N → ℝ) :
    avgSign (fun e => F fun j => e j * |a j|) = avgSign fun e => F fun j => e j * a j := by
  classical
  have h : ∑ e : Fin N → Bool, F (fun j => sg (e j) * |a j|)
      = ∑ e : Fin N → Bool, F (fun j => sg (e j) * a j) := by
    refine Fintype.sum_equiv (flipE fun j => decide (a j < 0)) _ _ fun e => congrArg F ?_
    funext j
    by_cases h : a j < 0
    · cases he : e j <;> simp [flipE, sg, h, he, abs_of_neg h]
    · cases he : e j <;> simp [flipE, sg, h, he, abs_of_nonneg (not_lt.mp h)]
  exact congrArg (fun x : ℝ => x / 2 ^ N) h

theorem meanPass_abs (a : Fin N → ℝ) : meanPass (fun l => |a l|) = meanPass a :=
  congrArg avgPerm (funext fun π =>
    avgSign_abs (fun v => (passages v : ℝ)) fun j => a (π j))

/-! ### Measurability and integrals -/

theorem measurable_passages : Measurable fun v : Fin N → ℝ => (passages v : ℝ) := by
  classical
  have hp : ∀ k, Measurable fun v : Fin N → ℝ => pos v k := fun k => by
    unfold pos; fun_prop
  have hs : Measurable fun v : Fin N → ℝ => ∑ j, v j := by fun_prop
  have h : (fun v : Fin N → ℝ => (passages v : ℝ)) = fun v =>
      ∑ k ∈ range N, (if pos v k * pos v (k + 1) < 0 then (1 : ℝ) else 0)
        + if pos v N * ∑ j, v j < 0 then (1 : ℝ) else 0 := by
    funext v
    simp only [passages, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_boole]
  rw [h]
  have h1 : Measurable fun v : Fin N → ℝ =>
      ∑ k ∈ range N, (if pos v k * pos v (k + 1) < 0 then (1 : ℝ) else 0) :=
    Finset.measurable_fun_sum _ fun k _ =>
      Measurable.ite (measurableSet_lt ((hp k).mul (hp (k + 1))) measurable_const)
        measurable_const measurable_const
  have h2 : Measurable fun v : Fin N → ℝ => if pos v N * ∑ j, v j < 0 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt ((hp N).mul hs) measurable_const)
      measurable_const measurable_const
  exact h1.add h2

theorem passages_le (v : Fin N → ℝ) : passages v ≤ N + 1 := by
  classical
  unfold passages
  have h := card_filter_le (range N) fun k => pos v k * pos v (k + 1) < 0
  rw [card_range] at h
  split_ifs <;> omega

section integrals

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem integrable_passages {T : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hT : Measurable T) :
    Integrable (fun a => (passages (T a) : ℝ)) (Measure.pi fun _ : Fin (n + 1) => μ) := by
  refine Integrable.of_bound (measurable_passages.comp hT).aestronglyMeasurable
    ((n + 1 + 1 : ℕ) : ℝ) (ae_of_all _ fun a => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast passages_le _

omit [IsProbabilityMeasure μ] in
theorem integral_passages_comp {T : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hT : MeasurePreserving T (Measure.pi fun _ : Fin (n + 1) => μ)
      (Measure.pi fun _ : Fin (n + 1) => μ)) :
    ∫ a, (passages (T a) : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫ a, (passages a : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  have h := integral_map (μ := Measure.pi fun _ : Fin (n + 1) => μ) hT.measurable.aemeasurable
    (f := fun a => (passages a : ℝ)) measurable_passages.aestronglyMeasurable
  rw [hT.map_eq] at h
  exact h.symm

/-- Fixed signs preserve the product of a symmetric law. -/
theorem measurePreserving_signs [μ.IsNegInvariant] (ε : Fin (n + 1) → ℝ)
    (hε : ∀ l, ε l = 1 ∨ ε l = -1) :
    MeasurePreserving (fun (a : Fin (n + 1) → ℝ) l => ε l * a l)
      (Measure.pi fun _ : Fin (n + 1) => μ) (Measure.pi fun _ : Fin (n + 1) => μ) := by
  refine measurePreserving_pi (fun _ : Fin (n + 1) => μ) (fun _ : Fin (n + 1) => μ)
    (f := fun l x => ε l * x) fun l => ?_
  rcases hε l with h | h
  · simp only [h, one_mul]
    exact MeasurePreserving.id μ
  · simp only [h, neg_one_mul]
    exact Measure.measurePreserving_neg μ

theorem measurePreserving_alt [μ.IsNegInvariant] :
    MeasurePreserving (alt : (Fin (n + 1) → ℝ) → _)
      (Measure.pi fun _ : Fin (n + 1) => μ) (Measure.pi fun _ : Fin (n + 1) => μ) :=
  measurePreserving_signs μ (fun l => (-1) ^ (l : ℕ)) fun _ => neg_one_pow_eq_or ℝ _

theorem measurePreserving_rev :
    MeasurePreserving (fun (a : Fin (n + 1) → ℝ) l => a (Fin.rev l))
      (Measure.pi fun _ : Fin (n + 1) => μ) (Measure.pi fun _ : Fin (n + 1) => μ) :=
  measurePreserving_comp_perm μ Fin.revPerm

/-- Almost surely there is no integer linear relation between the coefficients. -/
theorem ae_noRel [NullSingletonClass μ] : ∀ᵐ a ∂(Measure.pi fun _ : Fin (n + 1) => μ), NoRel a := by
  unfold NoRel
  rw [ae_all_iff]
  intro c
  by_cases hc : c = 0
  · exact ae_of_all _ fun a h => absurd hc h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have hi' : (c i : ℝ) ≠ 0 := by exact_mod_cast hi
  have hmeas : MeasurableSet {z : ℝ × (Fin n → ℝ) |
      (c i : ℝ) * z.1 + ∑ j : Fin n, (c (i.succAbove j) : ℝ) * z.2 j = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hnull : (μ.prod (Measure.pi fun _ : Fin n => μ)) {z : ℝ × (Fin n → ℝ) |
      (c i : ℝ) * z.1 + ∑ j : Fin n, (c (i.succAbove j) : ℝ) * z.2 j = 0} = 0 := by
    rw [Measure.prod_apply_symm hmeas]
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    refine Set.Subsingleton.measure_zero ?_ μ
    intro x hx x' hx'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx hx'
    exact mul_left_cancel₀ hi' (by linarith)
  have hpre := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i).measure_preimage
    hmeas.nullMeasurableSet
  rw [hnull] at hpre
  rw [ae_iff]
  refine measure_mono_null (fun a ha => ?_) hpre
  simp only [Set.mem_ofPred_eq, Classical.not_imp, not_not] at ha
  have h := ha.2
  rw [Fin.sum_univ_succAbove _ i] at h
  exact h

/-- The mean number of passages of random kicks, by averaging over signs and orders. -/
theorem integral_passages_eq [μ.IsNegInvariant] :
    ∫ a, (passages a : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫ a, meanPass a ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  have hT : ∀ (π : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1) → Bool),
      MeasurePreserving (fun (a : Fin (n + 1) → ℝ) j => sg (e j) * a (π j))
        (Measure.pi fun _ : Fin (n + 1) => μ) (Measure.pi fun _ : Fin (n + 1) => μ) := fun π e =>
    (measurePreserving_signs μ (fun j => sg (e j)) fun l => by
      cases e l <;> simp [sg]).comp (measurePreserving_comp_perm μ π)
  have hI := fun π e => integrable_passages μ (hT π e).measurable
  unfold meanPass avgPerm avgSign
  rw [integral_div, integral_finsetSum _ fun π _ =>
    (integrable_finsetSum _ fun e _ => hI π e).div_const _]
  have h1 : ∀ π : Equiv.Perm (Fin (n + 1)),
      ∫ a, (∑ e : Fin (n + 1) → Bool, (passages (fun j => sg (e j) * a (π j)) : ℝ)) / 2 ^ (n + 1)
        ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫ a, (passages a : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
    intro π
    rw [integral_div, integral_finsetSum _ fun e _ => hI π e]
    simp only [fun e => integral_passages_comp μ (hT π e)]
    simp
  simp only [h1]
  have hf : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hf]

theorem integrable_meanPass [μ.IsNegInvariant] :
    Integrable (fun a => meanPass a) (Measure.pi fun _ : Fin (n + 1) => μ) := by
  have h0 : ∀ (π : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1) → Bool),
      Integrable (fun a : Fin (n + 1) → ℝ => (passages (fun j => sg (e j) * a (π j)) : ℝ))
        (Measure.pi fun _ : Fin (n + 1) => μ) := fun π e =>
    integrable_passages μ (T := fun a j => sg (e j) * a (π j)) (by fun_prop)
  have h1 : ∀ π : Equiv.Perm (Fin (n + 1)),
      Integrable (fun a : Fin (n + 1) → ℝ =>
        avgSign fun e => (passages fun j => e j * a (π j) : ℝ))
        (Measure.pi fun _ : Fin (n + 1) => μ) := fun π =>
    (integrable_finsetSum univ fun e _ => h0 π e).div_const (2 ^ (n + 1))
  exact (integrable_finsetSum univ fun π _ => h1 π).div_const ((n + 1).factorial : ℝ)

theorem integral_passages_le [μ.IsNegInvariant] [NullSingletonClass μ] {c : ℝ}
    (h : ∀ b : Fin (n + 1) → ℝ, Generic b → meanPass b ≤ c) :
    ∫ a, (passages a : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤ c := by
  rw [integral_passages_eq]
  calc _ ≤ ∫ _, c ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
        refine integral_mono_ae (integrable_meanPass μ) (integrable_const c) ?_
        filter_upwards [ae_noRel μ] with a ha
        rw [← meanPass_abs]
        exact h _ ha.generic_abs
    _ = c := by simp

end integrals

end Reduction

open Reduction in
/-- A uniform bound for the mean number of passages bounds the mean number of real zeros. -/
theorem expectedZeros_le {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsymm : μ.map (fun x => -x) = μ) {c : ℝ}
    (h : ∀ b : Fin (n + 1) → ℝ, Generic b → meanPass b ≤ c) : expectedZeros μ n ≤ 4 * c := by
  have : μ.IsNegInvariant := ⟨hsymm⟩
  have hA := measurePreserving_alt (n := n) μ
  have hR := measurePreserving_rev (n := n) μ
  have hRA := hR.comp hA
  have i0 := integrable_passages (n := n) μ measurable_id
  have i1 := integrable_passages μ hR.measurable
  have i2 := integrable_passages μ hA.measurable
  have i3 := integrable_passages μ hRA.measurable
  have hc := integral_passages_le μ h
  have e1 := integral_passages_comp μ hR
  have e2 := integral_passages_comp μ hA
  have e3 := integral_passages_comp μ hRA
  have hle : expectedZeros μ n ≤ ∫ a : Fin (n + 1) → ℝ, ((passages (id a) : ℝ)
      + passages (fun l => a (Fin.rev l)) + passages (alt a)
      + passages (((fun (a : Fin (n + 1) → ℝ) l => a (Fin.rev l)) ∘ alt) a))
      ∂(Measure.pi fun _ => μ) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun a => Nat.cast_nonneg _)
      (((i0.add i1).add i2).add i3) ?_
    filter_upwards [ae_noRel μ] with a ha
    exact_mod_cast ncard_le ha
  have s1 := integral_add i0 i1
  have s2 := integral_add (i0.add i1) i2
  have s3 := integral_add ((i0.add i1).add i2) i3
  simp only [Pi.add_apply] at s1 s2 s3
  rw [s3, s2, s1, e1, e2, e3] at hle
  simp only [id] at hle
  linarith

end Shepp
