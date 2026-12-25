import Shepp.Gauss.Simple
import Shepp.TheoremD.Area
import Shepp.TheoremD.Half

/-!
# Charging a zero to its largest term

At a simple zero `x ∈ (0, 1)` with largest term `j` we have `x |P'(x)| ≤ ∑ |i - j| |a i| x ^ i`. For fixed
`i` the zeros are the solutions of `psi i a x = a i`, where `psi i a` does not depend on `a i`. The
area formula turns the sum over the zeros into an integral over `x`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace Shepp.Hull

variable {n : ℕ}

/-- The polynomial without the term `i`. -/
noncomputable def qs (i : Fin (n + 1)) (a : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ l ∈ univ.erase i, a l * x ^ (l : ℕ)

/-- Its derivative. -/
noncomputable def dq (i : Fin (n + 1)) (a : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ l ∈ univ.erase i, a l * ((l : ℕ) * x ^ ((l : ℕ) - 1))

/-- The value of the coefficient `i` for which `x` is a zero. -/
noncomputable def psi (i : Fin (n + 1)) (a : Fin (n + 1) → ℝ) (x : ℝ) : ℝ := -qs i a x / x ^ (i : ℕ)

/-- Its derivative. -/
noncomputable def dpsi (i : Fin (n + 1)) (a : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  -(dq i a x * x ^ (i : ℕ) - qs i a x * ((i : ℕ) * x ^ ((i : ℕ) - 1))) / (x ^ (i : ℕ)) ^ 2

lemma hasDerivAt_psi (i : Fin (n + 1)) (a : Fin (n + 1) → ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (psi i a) (dpsi i a x) x := by
  have h1 : HasDerivAt (qs i a) (dq i a x) x :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_pow (l : ℕ) x).const_mul (a l)
  have h2 := h1.neg.div (hasDerivAt_pow (i : ℕ) x) (pow_ne_zero _ hx)
  have e : dpsi i a x = (-dq i a x * x ^ (i : ℕ) - (-qs i a) x * ((i : ℕ) * x ^ ((i : ℕ) - 1)))
      / (x ^ (i : ℕ)) ^ 2 := by
    rw [Pi.neg_apply, dpsi]
    ring
  rw [e]
  exact h2

lemma qs_update (i : Fin (n + 1)) (a : Fin (n + 1) → ℝ) (t x : ℝ) :
    qs i (Function.update a i t) x = qs i a x :=
  sum_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]

lemma dq_update (i : Fin (n + 1)) (a : Fin (n + 1) → ℝ) (t x : ℝ) :
    dq i (Function.update a i t) x = dq i a x :=
  sum_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]

lemma mem_realZeros_update {i : Fin (n + 1)} {a : Fin (n + 1) → ℝ} {t x : ℝ} (hx : x ≠ 0) :
    x ∈ realZeros (Function.update a i t) ↔ psi i a x = t := by
  have h : ∑ l : Fin (n + 1), Function.update a i t l * x ^ (l : ℕ) = qs i a x + t * x ^ (i : ℕ) := by
    rw [← sum_erase_add _ _ (mem_univ i), Function.update_self, ← qs_update i a t x]
    rfl
  have hp : x ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hx
  change ∑ l : Fin (n + 1), Function.update a i t l * x ^ (l : ℕ) = 0 ↔ _
  rw [h, psi, div_eq_iff hp]
  constructor <;> intro h <;> linarith

lemma dsum_update {i : Fin (n + 1)} {a : Fin (n + 1) → ℝ} {t x : ℝ} (hx : x ≠ 0)
    (h : psi i a x = t) :
    Gauss.dsum (Function.update a i t) x = -(x ^ (i : ℕ) * dpsi i a x) := by
  have h1 : Gauss.dsum (Function.update a i t) x
      = dq i a x + t * ((i : ℕ) * x ^ ((i : ℕ) - 1)) := by
    unfold Gauss.dsum
    rw [← sum_erase_add _ _ (mem_univ i), Function.update_self, ← dq_update i a t x]
    rfl
  have hp : x ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hx
  rw [h1, ← h, psi, dpsi]
  field_simp
  ring

/-! ### The two weights -/

/-- `j` is a largest term at `x ∈ (0, 1)`. -/
def bigS (i j : Fin (n + 1)) : Set ((Fin (n + 1) → ℝ) × ℝ) :=
  {q | q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ l, |q.1 l| * q.2 ^ (l : ℕ) ≤ |q.1 j| * q.2 ^ (j : ℕ)) ∧ q.1 i ≠ 0}

/-- The share of the term `i` in the charge. -/
noncomputable def hh (i j : Fin (n + 1)) : (Fin (n + 1) → ℝ) × ℝ → ℝ≥0∞ :=
  (bigS i j).indicator fun q =>
    ENNReal.ofReal (|q.1 i| * q.2 ^ (i : ℕ) / (q.2 * |Gauss.dsum q.1 q.2|))

/-- `j` is a largest term at `x` if the coefficient `i` makes `x` a zero. -/
def topS (i j : Fin (n + 1)) : Set ((Fin (n + 1) → ℝ) × ℝ) :=
  {q | psi i q.1 q.2 ≠ 0 ∧ |psi i q.1 q.2| * q.2 ^ (i : ℕ) ≤ |q.1 j| * q.2 ^ (j : ℕ) ∧
    ∀ l ∈ (univ.erase i).erase j, |q.1 l| * q.2 ^ (l : ℕ) ≤ |q.1 j| * q.2 ^ (j : ℕ)}

/-- The integrand after the area formula. -/
noncomputable def top (f : ℝ → ℝ) (i j : Fin (n + 1)) : (Fin (n + 1) → ℝ) × ℝ → ℝ≥0∞ :=
  (topS i j).indicator fun q => ENNReal.ofReal (f (Real.log |psi i q.1 q.2|) / q.2)

lemma measurable_term (l : Fin (n + 1)) :
    Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => |q.1 l| * q.2 ^ (l : ℕ) := by fun_prop

lemma measurable_psi (i : Fin (n + 1)) :
    Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => psi i q.1 q.2 := by
  unfold psi qs; fun_prop

lemma measurable_dpsi (i : Fin (n + 1)) (a : Fin (n + 1) → ℝ) : Measurable (dpsi i a) := by
  unfold dpsi qs dq; fun_prop

lemma measurable_dsum :
    Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => Gauss.dsum q.1 q.2 := by
  unfold Gauss.dsum; fun_prop

lemma measurable_hh (i j : Fin (n + 1)) : Measurable (hh i j) := by
  have m1 : MeasurableSet (bigS i j) := by
    have e : bigS i j = {q : (Fin (n + 1) → ℝ) × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1} ∩
        ((⋂ l, {q | |q.1 l| * q.2 ^ (l : ℕ) ≤ |q.1 j| * q.2 ^ (j : ℕ)}) ∩ {q | q.1 i ≠ 0}) := by
      ext q; simp [bigS]
    rw [e]
    refine (measurable_snd measurableSet_Ioo).inter ((MeasurableSet.iInter fun l =>
      measurableSet_le (measurable_term l) (measurable_term j)).inter ?_)
    exact ((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton 0).compl
  refine Measurable.indicator ?_ m1
  exact ((measurable_term i).div (measurable_snd.mul
    (continuous_abs.measurable.comp measurable_dsum))).ennreal_ofReal

lemma measurable_top {f : ℝ → ℝ} (hf : Measurable f) (i j : Fin (n + 1)) :
    Measurable (top f i j) := by
  have m1 : MeasurableSet (topS i j) := by
    have e : topS i j = {q : (Fin (n + 1) → ℝ) × ℝ | psi i q.1 q.2 ≠ 0} ∩
        ({q | |psi i q.1 q.2| * q.2 ^ (i : ℕ) ≤ |q.1 j| * q.2 ^ (j : ℕ)} ∩
          ⋂ l ∈ (univ.erase i).erase j, {q | |q.1 l| * q.2 ^ (l : ℕ) ≤ |q.1 j| * q.2 ^ (j : ℕ)}) := by
      ext q
      simp only [topS, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    refine ((measurable_psi i) (measurableSet_singleton 0).compl).inter
      ((measurableSet_le ((continuous_abs.measurable.comp (measurable_psi i)).mul
        (measurable_snd.pow_const _)) (measurable_term j)).inter ?_)
    exact MeasurableSet.biInter (Finset.countable_toSet ((univ.erase i).erase j)) fun l _ =>
      measurableSet_le (measurable_term l) (measurable_term j)
  refine Measurable.indicator ?_ m1
  exact ((hf.comp (Real.measurable_log.comp (continuous_abs.measurable.comp
    (measurable_psi i)))).div measurable_snd).ennreal_ofReal

/-- **The charge**: at a simple zero the shares add up to at least one. -/
lemma one_le_charge {a : Fin (n + 1) → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h0 : x ∈ realZeros a)
    (h1 : Gauss.dsum a x ≠ 0) (ha : ∀ l, a l ≠ 0) :
    1 ≤ ∑ i : Fin (n + 1), ∑ j ∈ univ.erase i, ENNReal.ofReal |(i : ℝ) - j| * hh i j (a, x) := by
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun l : Fin (n + 1) => |a l| * x ^ (l : ℕ))
    ⟨0, mem_univ _⟩
  have hx0 : 0 < x := hx.1
  have hd : 0 < x * |Gauss.dsum a x| := mul_pos hx0 (abs_pos.2 h1)
  have h0' : ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0 := h0
  have e1 : x * Gauss.dsum a x = ∑ l : Fin (n + 1), ((l : ℝ) - j) * (a l * x ^ (l : ℕ)) := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, h0', mul_zero, sub_zero, Gauss.dsum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rcases Nat.eq_zero_or_pos (l : ℕ) with h | h
    · simp [h]
    · have : x * x ^ ((l : ℕ) - 1) = x ^ (l : ℕ) := mul_pow_sub_one h.ne' x
      rw [← this]; ring
  have h2 : x * |Gauss.dsum a x| ≤ ∑ l : Fin (n + 1), |(l : ℝ) - j| * (|a l| * x ^ (l : ℕ)) := by
    calc x * |Gauss.dsum a x| = |x * Gauss.dsum a x| := by rw [abs_mul, abs_of_pos hx0]
      _ ≤ ∑ l : Fin (n + 1), |((l : ℝ) - j) * (a l * x ^ (l : ℕ))| := by
          rw [e1]; exact abs_sum_le_sum_abs _ _
      _ = _ := sum_congr rfl fun l _ => by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos hx0 (l : ℕ))]
  have h3 : 1 ≤ ∑ l : Fin (n + 1),
      |(l : ℝ) - j| * (|a l| * x ^ (l : ℕ) / (x * |Gauss.dsum a x|)) := by
    simp_rw [← mul_div_assoc]
    rw [← sum_div, one_le_div hd]
    exact h2
  have hmem : ∀ i, (a, x) ∈ bigS i j := fun i => ⟨hx, fun l => hj l (mem_univ l), ha i⟩
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (∑ l : Fin (n + 1),
        |(l : ℝ) - j| * (|a l| * x ^ (l : ℕ) / (x * |Gauss.dsum a x|))) := ENNReal.ofReal_le_ofReal h3
    _ = ∑ i : Fin (n + 1), ENNReal.ofReal |(i : ℝ) - j| * hh i j (a, x) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun l _ => by positivity]
        refine sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul (abs_nonneg _), hh, Set.indicator_of_mem (hmem i)]
    _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        by_cases hij : j = i
        · subst hij; simp
        · exact single_le_sum (f := fun j : Fin (n + 1) => ENNReal.ofReal |(i : ℝ) - j| * hh i j (a, x))
            (fun _ _ => zero_le) (mem_erase.2 ⟨hij, mem_univ j⟩)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {β : ℝ}

/-- The area formula in the coefficient `i`. -/
lemma pair_le (H : Hyp μ f β) {i j : Fin (n + 1)} (hij : j ≠ i) :
    ∫⁻ a, ∫⁻ x, hh i j (a, x) ∂(zeroMeasure a) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ 2⁻¹ * ∫⁻ a, (∫⁻ x in Set.Ioo (0 : ℝ) 1, top f i j (a, x))
        ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  have mZ : Measurable fun a : Fin (n + 1) → ℝ => ∫⁻ x, hh i j (a, x) ∂(zeroMeasure a) :=
    measurable_lintegral_zeroMeasure (measurable_hh i j)
  rw [lintegral_update mZ i, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun a => ?_
  have mZa : Measurable fun t => ∫⁻ x, hh i j (Function.update a i t, x)
      ∂(zeroMeasure (Function.update a i t)) := mZ.comp (measurable_update a)
  rw [H.lintegral_law' mZa]
  refine mul_le_mul_right ?_ _
  have mw : Measurable fun x => top f i j (a, x) := (measurable_top H.meas i j).comp measurable_prodMk_left
  refine (lintegral_mono fun t => ?_).trans (lintegral_branches_le measurableSet_Ioo
    (fun x hx => hasDerivAt_psi i a hx.1.ne') (measurable_dpsi i a) mw)
  by_cases ht : t = 0
  · have : ∀ x, hh i j (Function.update a i t, x) = 0 := fun x => by
      have h1 : (Function.update a i t, x) ∉ bigS i j := fun h => h.2.2 (by simp [ht])
      exact Set.indicator_of_notMem h1 _
    simp_rw [this, lintegral_zero, mul_zero]
    exact zero_le
  have ha : Function.update a i t ≠ 0 := fun h => ht (by
    have := congrFun h i
    simpa using this)
  have hfin := (finite_realZeros_and_ncard_le ha).1
  set B := branch (Set.Ioo (0 : ℝ) 1) (psi i a) (dpsi i a) t with hB
  have hBZ : B ⊆ realZeros (Function.update a i t) := fun x hx =>
    (mem_realZeros_update hx.1.1.ne').2 hx.2.1
  have mB : MeasurableSet B := (hfin.subset hBZ).measurableSet
  rw [zeroMeasure_of_ne ha, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ x in realZeros (Function.update a i t),
        ENNReal.ofReal (f (Real.log |t|) / |t|) * hh i j (Function.update a i t, x) ∂Measure.count
      ≤ ∫⁻ x in realZeros (Function.update a i t),
        B.indicator (fun x => top f i j (a, x) / ENNReal.ofReal |dpsi i a x|) x ∂Measure.count := by
        refine setLIntegral_mono' hfin.measurableSet fun x hx => ?_
        by_cases hb : (Function.update a i t, x) ∈ bigS i j
        · have hx0 : 0 < x := hb.1.1
          have hψ : psi i a x = t := (mem_realZeros_update hx0.ne').1 hx
          have hds := dsum_update hx0.ne' hψ
          rw [hh, Set.indicator_of_mem hb]
          simp only [Function.update_self]
          by_cases hd : dpsi i a x = 0
          · rw [hds, hd]; simp
          have hxB : x ∈ B := ⟨hb.1, hψ, hd⟩
          have hT : (a, x) ∈ topS i j := by
            refine ⟨by simpa only [hψ] using ht, ?_, fun l hl => ?_⟩
            · have := hb.2.1 i
              simpa only [Function.update_self, Function.update_of_ne hij, hψ] using this
            · have := hb.2.1 l
              simpa only [Function.update_of_ne hij,
                Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hl))] using this
          rw [Set.indicator_of_mem hxB, top, Set.indicator_of_mem hT]
          simp only [hψ]
          have hd0 : 0 < |dpsi i a x| := abs_pos.2 hd
          have ht0 : 0 < |t| := abs_pos.2 ht
          have hp : 0 < x ^ (i : ℕ) := pow_pos hx0 _
          rw [← ENNReal.ofReal_div_of_pos hd0,
            ← ENNReal.ofReal_mul (div_nonneg (H.nonneg _) ht0.le)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [hds, abs_neg, abs_mul, abs_of_pos hp]
          field_simp
        · rw [hh, Set.indicator_of_notMem hb, mul_zero]
          exact zero_le
    _ = ∫⁻ x in B ∩ realZeros (Function.update a i t),
        top f i j (a, x) / ENNReal.ofReal |dpsi i a x| ∂Measure.count := setLIntegral_indicator mB _
    _ ≤ _ := lintegral_mono_set Set.inter_subset_left

/-- **Step 1**, in the variable `x`. -/
theorem count_le (H : Hyp μ f β) :
    ∫⁻ a, ((realZeros a ∩ Set.Ioo 0 1).ncard : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ ∑ i : Fin (n + 1), ∑ j ∈ univ.erase i, ENNReal.ofReal |(i : ℝ) - j| *
        (2⁻¹ * ∫⁻ a, (∫⁻ x in Set.Ioo (0 : ℝ) 1, top f i j (a, x))
          ∂(Measure.pi fun _ : Fin (n + 1) => μ)) := by
  have : NullSingletonClass μ := ⟨H.singleton⟩
  have hz : ∀ᵐ a ∂(Measure.pi fun _ : Fin (n + 1) => μ), ∀ l, a l ≠ 0 := by
    rw [ae_all_iff]
    intro l
    exact (measurePreserving_eval (fun _ : Fin (n + 1) => μ) l).quasiMeasurePreserving.ae
      H.ae_ne_zero
  have mh : ∀ i j : Fin (n + 1), Measurable (hh i j) := measurable_hh
  have mc : ∀ i j : Fin (n + 1), Measurable fun q : (Fin (n + 1) → ℝ) × ℝ =>
      ENNReal.ofReal |(i : ℝ) - j| * hh i j q := fun i j => (mh i j).const_mul _
  have mZ : ∀ i j : Fin (n + 1), Measurable fun a : Fin (n + 1) → ℝ =>
      ENNReal.ofReal |(i : ℝ) - j| * ∫⁻ x, hh i j (a, x) ∂(zeroMeasure a) := fun i j =>
    (measurable_lintegral_zeroMeasure (mh i j)).const_mul _
  calc ∫⁻ a, ((realZeros a ∩ Set.Ioo 0 1).ncard : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ ∫⁻ a, ∫⁻ x, ∑ i : Fin (n + 1), ∑ j ∈ univ.erase i, ENNReal.ofReal |(i : ℝ) - j| *
          hh i j (a, x) ∂(zeroMeasure a) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hz, Gauss.ae_simple (n := n) μ] with a ha hs
        have ha0 : a ≠ 0 := fun h => ha 0 (by rw [h]; rfl)
        have hfin := (finite_realZeros_and_ncard_le ha0).1
        rw [← zeroMeasure_apply ha0 measurableSet_Ioo, ← lintegral_indicator_one measurableSet_Ioo,
          zeroMeasure_of_ne ha0]
        refine setLIntegral_mono' hfin.measurableSet fun x hx => ?_
        by_cases hx1 : x ∈ Set.Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx1]
          exact one_le_charge hx1 hx (hs x hx) ha
        · rw [Set.indicator_of_notMem hx1]
          exact zero_le
    _ = ∫⁻ a, ∑ i : Fin (n + 1), ∑ j ∈ univ.erase i, ENNReal.ofReal |(i : ℝ) - j| *
          ∫⁻ x, hh i j (a, x) ∂(zeroMeasure a) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
        refine lintegral_congr fun a => ?_
        have mc' : ∀ i j : Fin (n + 1), Measurable fun x : ℝ =>
            ENNReal.ofReal |(i : ℝ) - j| * hh i j (a, x) := fun i j =>
          (mc i j).comp measurable_prodMk_left
        rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => mc' i j]
        refine sum_congr rfl fun i _ => ?_
        rw [lintegral_finsetSum _ fun j _ => mc' i j]
        exact sum_congr rfl fun j _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∑ i : Fin (n + 1), ∑ j ∈ univ.erase i, ENNReal.ofReal |(i : ℝ) - j| *
          ∫⁻ a, ∫⁻ x, hh i j (a, x) ∂(zeroMeasure a) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
        rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => mZ i j]
        refine sum_congr rfl fun i _ => ?_
        rw [lintegral_finsetSum _ fun j _ => mZ i j]
        exact sum_congr rfl fun j _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
        exact mul_le_mul_right (pair_le H (ne_of_mem_erase hj)) _

/-! ### From `x` to the lines -/

/-- The substitution `x = exp (-s)`. -/
lemma lintegral_Ioo_exp_neg (G : ℝ → ℝ≥0∞) : ∫⁻ x in Set.Ioo (0 : ℝ) 1, G x
    = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) * G (Real.exp (-s)) := by
  have hd : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-s)) (Set.Ioi 0) s := by
    intro s _
    have := ((hasDerivAt_neg s).exp).hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
    simpa using this
  have hi : Set.InjOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) := fun s _ s' _ h =>
    neg_injective (Real.exp_injective h)
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi G
  have e : (fun s : ℝ => Real.exp (-s)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
    · rintro ⟨h0, h1⟩
      exact ⟨-Real.log x, by linarith [Real.log_neg h0 h1], by rw [neg_neg, Real.exp_log h0]⟩
  rw [e] at h
  simpa only [abs_neg, Real.abs_exp] using h

/-- The bound of Step 2 at the line with intercept `z` and slope `s`. -/
noncomputable def lineBound (lam : Measure ℝ) (f : ℝ → ℝ) (β : ℝ) (i j : Fin (n + 1)) (z s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (f (z + i * s)) * (2⁻¹ * ∏ l ∈ (univ.erase i).erase j, lam (Set.Iic (z + l * s))
    + ∑ l ∈ (univ.erase i).erase j, ENNReal.ofReal (f (z + l * s) * Cb β) *
      ∏ r ∈ ((univ.erase i).erase j).erase l, lam (Set.Iic (z + r * s)))

/-- One sign of the largest coefficient. -/
lemma top_le (f : ℝ → ℝ) {i j : Fin (n + 1)} (hij : j ≠ i) (z s : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (a : Fin (n + 1) → ℝ) :
    ENNReal.ofReal (Real.exp (-s)) *
        top f i j (Function.update a j (σ * Real.exp (z + j * s)), Real.exp (-s))
      ≤ ({a | 1 + Rs ((univ.erase i).erase j) (fun l => σ * Real.exp (-(z + l * s))) a ≠ 0 ∧
          |1 + Rs ((univ.erase i).erase j) (fun l => σ * Real.exp (-(z + l * s))) a| ≤ 1} ∩
          Qs ((univ.erase i).erase j) fun l => z + l * s).indicator
        (fun a => ENNReal.ofReal (f (z + i * s + Real.log
          |1 + Rs ((univ.erase i).erase j) (fun l => σ * Real.exp (-(z + l * s))) a|))) a := by
  set J := (univ.erase i).erase j with hJ
  set c : Fin (n + 1) → ℝ := fun l => σ * Real.exp (-(z + l * s)) with hc
  set a' := Function.update a j (σ * Real.exp (z + j * s)) with ha'
  by_cases hT : (a', Real.exp (-s)) ∈ topS i j
  swap
  · rw [top, Set.indicator_of_notMem hT, mul_zero]
    exact zero_le
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hpow : ∀ l : Fin (n + 1), Real.exp (-s) ^ (l : ℕ) = Real.exp (-(l * s)) := fun l => by
    rw [← Real.exp_natCast_mul]; ring_nf
  have hj : a' j = σ * Real.exp (z + j * s) := by rw [ha', Function.update_self]
  have hl : ∀ l ∈ J, a' l = a l := fun l hl => by
    rw [ha', Function.update_of_ne (ne_of_mem_erase hl)]
  have hjj : |a' j| * Real.exp (-s) ^ (j : ℕ) = Real.exp z := by
    rw [hj, hpow, abs_mul, hσa, one_mul, Real.abs_exp, ← Real.exp_add]; ring_nf
  have hq : qs i a' (Real.exp (-s)) = σ * Real.exp z * (1 + Rs J c a) := by
    unfold qs Rs
    rw [← sum_erase_add _ _ (mem_erase.2 ⟨hij, mem_univ j⟩), ← hJ, mul_add, mul_one, mul_sum,
      add_comm]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun l hl' => ?_)
    · rw [hj, hpow, mul_assoc, ← Real.exp_add]; ring_nf
    · rw [hl l hl', hpow]
      simp only [hc]
      calc a l * Real.exp (-(l * s)) = (σ * σ) * (Real.exp z * Real.exp (-(z + l * s))) * a l := by
            rw [hσ2, one_mul, ← Real.exp_add]; ring_nf
        _ = _ := by ring
  have hψ : |psi i a' (Real.exp (-s))| = Real.exp (z + i * s) * |1 + Rs J c a| := by
    rw [psi, hq, hpow, abs_div, abs_neg, abs_mul, abs_mul, hσa, one_mul, Real.abs_exp, Real.abs_exp,
      div_eq_iff (Real.exp_pos _).ne', mul_right_comm, ← Real.exp_add]
    ring_nf
  obtain ⟨h1, h2, h3⟩ := hT
  simp only at h1 h2 h3
  have k1 : 1 + Rs J c a ≠ 0 := by
    intro h
    rw [h, abs_zero, mul_zero, abs_eq_zero] at hψ
    exact h1 hψ
  have k2 : |1 + Rs J c a| ≤ 1 := by
    rw [hjj, hψ, hpow, mul_right_comm, ← Real.exp_add,
      show z + (i : ℝ) * s + -((i : ℝ) * s) = z by ring] at h2
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (Real.exp_pos z)
  have k3 : a ∈ Qs J fun l => z + l * s := by
    intro l hl'
    have h4 := h3 l hl'
    rw [hjj, hl l hl', hpow, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      ← Real.exp_add] at h4
    exact h4
  have hmem : a ∈ {a | 1 + Rs J c a ≠ 0 ∧ |1 + Rs J c a| ≤ 1} ∩ Qs J fun l => z + l * s :=
    ⟨⟨k1, k2⟩, k3⟩
  have hmem' : (a', Real.exp (-s)) ∈ topS i j := ⟨h1, h2, h3⟩
  rw [Set.indicator_of_mem hmem, top, Set.indicator_of_mem hmem',
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne', hψ, Real.log_mul (Real.exp_pos _).ne'
    (abs_pos.2 k1).ne', Real.log_exp]

/-- Integrate one coefficient against the density of its logarithm. -/
lemma lintegral_coord (H : Hyp μ f β) (j : Fin (n + 1)) {m : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (mm : Measurable m) : ∫⁻ a, m a ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫⁻ y, 2⁻¹ * (ENNReal.ofReal (f y) *
        ((∫⁻ a, m (Function.update a j (Real.exp y)) ∂(Measure.pi fun _ : Fin (n + 1) => μ))
          + ∫⁻ a, m (Function.update a j (-Real.exp y)) ∂(Measure.pi fun _ : Fin (n + 1) => μ))) := by
  have mup' : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => Function.update q.1 j q.2 :=
    measurable_update' (X := fun _ : Fin (n + 1) => ℝ)
  have mu : ∀ g : ℝ → ℝ, Measurable g →
      Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => m (Function.update q.1 j (g q.2)) := fun g hg =>
    mm.comp (mup'.comp (measurable_fst.prodMk (hg.comp measurable_snd)))
  have mup := mu Real.exp Real.measurable_exp
  have mun := mu (fun y => -Real.exp y) Real.measurable_exp.neg
  set K : (Fin (n + 1) → ℝ) → ℝ → ℝ≥0∞ := fun a y => 2⁻¹ * (ENNReal.ofReal (f y) *
      (m (Function.update a j (Real.exp y)) + m (Function.update a j (-Real.exp y)))) with hK
  have e1 : ∀ a, ∫⁻ t, m (Function.update a j t) ∂μ = ∫⁻ y, K a y := fun a => by
    have m2 : Measurable fun t => m (Function.update a j t) := mm.comp (measurable_update a)
    simp only [hK]
    rw [lintegral_const_mul' _ _ (by simp)]
    exact H.lintegral_law m2
  have mj : Measurable (Function.uncurry K) := by
    have m3 : Measurable fun q : (Fin (n + 1) → ℝ) × ℝ => ENNReal.ofReal (f q.2) :=
      (H.meas.comp measurable_snd).ennreal_ofReal
    exact (m3.mul (mup.add mun)).const_mul 2⁻¹
  calc ∫⁻ a, m a ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫⁻ a, ∫⁻ t, m (Function.update a j t) ∂μ ∂(Measure.pi fun _ : Fin (n + 1) => μ) :=
        lintegral_update mm j
    _ = ∫⁻ a, (∫⁻ y, K a y) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := lintegral_congr e1
    _ = ∫⁻ y, ∫⁻ a, K a y ∂(Measure.pi fun _ : Fin (n + 1) => μ) :=
        lintegral_lintegral_swap mj.aemeasurable
    _ = _ := by
        refine lintegral_congr fun y => ?_
        have m0 : Measurable fun a : Fin (n + 1) → ℝ => Function.update a j (Real.exp y) :=
          mup'.comp (measurable_id.prodMk measurable_const)
        have m1 : Measurable fun a => m (Function.update a j (Real.exp y)) := mm.comp m0
        simp only [hK]
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left m1]

/-- Integrate the largest coefficient and apply Step 2. -/
lemma pair_le' (H : Hyp μ f β) {i j : Fin (n + 1)} (hij : j ≠ i)
    (hJ : ((univ.erase i).erase j).Nonempty) :
    ∫⁻ a, (∫⁻ x in Set.Ioo (0 : ℝ) 1, top f i j (a, x)) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (f (z + j * s)) *
        lineBound (logLaw μ) f β i j z s := by
  have mt := measurable_top (n := n) H.meas i j
  rw [lintegral_lintegral_swap (f := fun a x => top f i j (a, x)) mt.aemeasurable,
    lintegral_Ioo_exp_neg]
  refine setLIntegral_mono' measurableSet_Ioi fun s _ => ?_
  have mm : Measurable fun a : Fin (n + 1) → ℝ =>
      ENNReal.ofReal (Real.exp (-s)) * top f i j (a, Real.exp (-s)) :=
    (mt.comp measurable_prodMk_right).const_mul _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_coord H j mm]
  have key : ∀ (σ z : ℝ), (σ = 1 ∨ σ = -1) →
      ∫⁻ a, ENNReal.ofReal (Real.exp (-s)) *
        top f i j (Function.update a j (σ * Real.exp (z + j * s)), Real.exp (-s))
          ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤ lineBound (logLaw μ) f β i j z s := by
    intro σ z hσ
    refine (lintegral_mono fun a => top_le f hij z s hσ a).trans ?_
    refine half2 H hJ (z + i * s) (fun l => z + l * s) (c := fun l => σ * Real.exp (-(z + l * s)))
      fun l => ?_
    rcases hσ with h | h <;> simp [h]
  rw [← lintegral_add_right_eq_self (fun y : ℝ => 2⁻¹ * (ENNReal.ofReal (f y) * _)) ((j : ℝ) * s)]
  refine lintegral_mono fun z => ?_
  have k1 := key 1 z (Or.inl rfl)
  have k2 := key (-1) z (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at k1 k2
  refine (mul_le_mul_right (mul_le_mul_right (add_le_add k1 k2) _) _).trans (le_of_eq ?_)
  calc 2⁻¹ * (ENNReal.ofReal (f (z + j * s)) *
        (lineBound (logLaw μ) f β i j z s + lineBound (logLaw μ) f β i j z s))
      = (2⁻¹ * 2) * (ENNReal.ofReal (f (z + j * s)) * lineBound (logLaw μ) f β i j z s) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **Steps 1 and 2**: the zeros in `(0, 1)` against an integral over all lines. -/
theorem count_le' (H : Hyp μ f β) (hn : 2 ≤ n) :
    ∫⁻ a, ((realZeros a ∩ Set.Ioo 0 1).ncard : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ ∑ i : Fin (n + 1), ∑ j ∈ univ.erase i, ENNReal.ofReal |(i : ℝ) - j| *
        (2⁻¹ * ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (f (z + j * s)) *
          lineBound (logLaw μ) f β i j z s) := by
  refine (count_le H).trans (sum_le_sum fun i _ => sum_le_sum fun j hj => ?_)
  refine mul_le_mul_right (mul_le_mul_right (pair_le' H (ne_of_mem_erase hj) ?_) _) _
  rw [← card_pos, card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  omega

end Shepp.Hull
