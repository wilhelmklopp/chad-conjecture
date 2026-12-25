import Shepp.TheoremD.Charge
import Shepp.TheoremD.EdgeIntegral
import Shepp.Hull.Degrees
import Shepp.Gauss.Main
import Shepp.Gauss.Multiplicity

/-!
# Theorem D of the supplement

For symmetric laws whose `log |a|` has a density `f` with `f / T → 0` and `exp (β u) f u` nondecreasing
for some `β < 1/2`, the mean number of real zeros is at most the mean number of hull edges plus
`o(log n)`.
-/

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace Shepp.Hull

variable {n : ℕ}

/-! ### Step 4: the error term for one line -/

lemma le_exp_half (x : ℝ) : x ≤ Real.exp (x / 2) := by
  rcases le_or_gt x 0 with h | h
  · exact h.trans (Real.exp_pos _).le
  · have h1 := Real.add_one_le_exp (x / 4)
    have h2 : Real.exp (x / 2) = Real.exp (x / 4) * Real.exp (x / 4) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    nlinarith [sq_nonneg (x / 4 - 1)]

lemma err_le {t φ : Fin (n + 1) → ℝ} (h0 : ∀ l, 0 ≤ t l) (h1 : ∀ l, t l ≤ 1) {κ C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ l, φ l ≤ κ * t l) (hκ : 0 ≤ κ) (i j : Fin (n + 1)) :
    ∑ l ∈ (univ.erase i).erase j, φ l * C * ∏ r ∈ ((univ.erase i).erase j).erase l, (1 - t r)
      ≤ C * κ * Real.exp 3 * Real.exp (-(∑ l, t l) / 2) := by
  set J := (univ.erase i).erase j with hJ
  set L := ∑ l, t l with hL
  have hprod : ∀ l ∈ J, ∏ r ∈ J.erase l, (1 - t r) ≤ Real.exp 3 * Real.exp (-L) := by
    intro l hl
    have h2 : ∏ r ∈ J.erase l, (1 - t r) ≤ ∏ r ∈ J.erase l, Real.exp (-t r) :=
      Finset.prod_le_prod₀ (fun r _ => sub_nonneg.2 (h1 r)) fun r _ => by
        linarith [Real.add_one_le_exp (-t r)]
    refine h2.trans ?_
    rw [← Real.exp_sum, ← Real.exp_add, sum_neg_distrib]
    refine Real.exp_le_exp.2 ?_
    have e1 := add_sum_erase J t hl
    have e2 : ∑ r ∈ univ.erase i, t r ≤ ∑ r ∈ J, t r + 1 := by
      by_cases hj : j ∈ univ.erase i
      · have := add_sum_erase (univ.erase i) t hj
        rw [← hJ] at this
        linarith [h1 j]
      · rw [hJ, erase_eq_of_notMem hj]; linarith
    have e3 := add_sum_erase univ t (mem_univ i)
    linarith [h1 i, h1 l]
  have hL0 : 0 ≤ L := sum_nonneg fun l _ => h0 l
  calc ∑ l ∈ J, φ l * C * ∏ r ∈ J.erase l, (1 - t r)
      ≤ ∑ l ∈ J, κ * t l * C * (Real.exp 3 * Real.exp (-L)) := by
        refine sum_le_sum fun l hl => ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_right (hφ l) hC) (hprod l hl)
          (prod_nonneg fun r _ => sub_nonneg.2 (h1 r)) ?_
        exact mul_nonneg (mul_nonneg hκ (h0 l)) hC
    _ = C * κ * Real.exp 3 * ((∑ l ∈ J, t l) * Real.exp (-L)) := by
        rw [sum_mul, mul_sum]
        exact sum_congr rfl fun l _ => by ring
    _ ≤ C * κ * Real.exp 3 * Real.exp (-L / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h3 : ∑ l ∈ J, t l ≤ L :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => h0 l
        calc (∑ l ∈ J, t l) * Real.exp (-L) ≤ Real.exp (L / 2) * Real.exp (-L) :=
              mul_le_mul_of_nonneg_right (h3.trans (le_exp_half L)) (Real.exp_pos _).le
          _ = Real.exp (-L / 2) := by rw [← Real.exp_add]; ring_nf

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {β : ℝ}

/-- The bound of Step 2 for one line, main term and error term. -/
lemma lineBound_le (H : Hyp μ f β) {κ : ℝ} (hκ : 0 ≤ κ) (i j : Fin (n + 1)) (z s : ℝ)
    (hf : ∀ l : Fin (n + 1), f (z + l * s) ≤ κ * T (logLaw μ) (z + l * s)) :
    lineBound (logLaw μ) f β i j z s ≤ ENNReal.ofReal (f (z + i * s)) *
      (2⁻¹ * ∏ l ∈ (univ.erase i).erase j, logLaw μ (Set.Iio (z + l * s))
        + ENNReal.ofReal (Cb β * κ * Real.exp 3) *
          ENNReal.ofReal (Real.exp (-(∑ l : Fin (n + 1), T (logLaw μ) (z + l * s)) / 2))) := by
  have hT0 := T_nonneg (logLaw μ)
  have hT1 := T_le_one (logLaw μ)
  have hC := Cb_nonneg H.lt_half
  unfold lineBound
  refine mul_le_mul_right (add_le_add (le_of_eq ?_) ?_) _
  · congr 1
    refine prod_congr rfl fun l _ => ?_
    have : NullSingletonClass (logLaw μ) := ⟨H.logLaw_singleton⟩
    exact measure_congr Iio_ae_eq_Iic.symm
  · have e : ∀ l : Fin (n + 1), ENNReal.ofReal (f (z + l * s) * Cb β) *
        ∏ r ∈ ((univ.erase i).erase j).erase l, logLaw μ (Set.Iic (z + r * s))
          = ENNReal.ofReal (f (z + l * s) * Cb β *
            ∏ r ∈ ((univ.erase i).erase j).erase l, (1 - T (logLaw μ) (z + r * s))) := by
      intro l
      simp_rw [measure_Iic]
      rw [← ENNReal.ofReal_prod_of_nonneg fun r _ => sub_nonneg.2 (hT1 _),
        ← ENNReal.ofReal_mul (mul_nonneg (H.nonneg _) hC)]
    simp_rw [e]
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (mul_nonneg (H.nonneg _) hC)
        (prod_nonneg fun r _ => sub_nonneg.2 (hT1 _)),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (err_le (t := fun l => T (logLaw μ) (z + l * s))
      (φ := fun l => f (z + l * s)) (fun l => hT0 _) (fun l => hT1 _) hC hf hκ i j)

/-! ### Step 3: the main term -/

/-- A symmetric sum over the pairs. -/
lemma sum_erase_eq {G : Fin (n + 1) → Fin (n + 1) → ℝ≥0∞} (hG : ∀ i j, G i j = G j i) :
    ∑ i, ∑ j ∈ univ.erase i, G i j = 2 * ∑ i, ∑ j ∈ Ioi i, G i j := by
  have h1 : ∀ i : Fin (n + 1), ∑ j ∈ univ.erase i, G i j = ∑ j ∈ Iio i, G i j + ∑ j ∈ Ioi i, G i j := by
    intro i
    rw [← sum_union (disjoint_left.2 fun j h h' => lt_asymm (mem_Iio.1 h) (mem_Ioi.1 h'))]
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact lt_or_lt_iff_ne.symm
  simp_rw [h1]
  rw [sum_add_distrib, two_mul]
  congr 1
  rw [sum_comm' (t' := univ) (s' := fun j => Ioi j) (by simp)]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hG i j

/-- The integral of Steps 1 and 2 for one pair. -/
noncomputable def pairInt (lam : Measure ℝ) (f : ℝ → ℝ) (β : ℝ) (i j : Fin (n + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal |(i : ℝ) - j| * ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (f (z + j * s)) *
    lineBound lam f β i j z s

lemma pairInt_symm (lam : Measure ℝ) (f : ℝ → ℝ) (β : ℝ) (i j : Fin (n + 1)) :
    pairInt lam f β i j = pairInt lam f β j i := by
  unfold pairInt lineBound
  rw [abs_sub_comm, erase_right_comm]
  simp_rw [mul_left_comm (ENNReal.ofReal (f (_ + (j : ℝ) * _)))]

lemma measurable_Iio_height (lam : Measure ℝ) (l : ℝ) :
    Measurable fun q : ℝ × ℝ => lam (Set.Iio (q.2 + l * q.1)) := by
  have hm : Monotone fun x : ℝ => lam (Set.Iio x) := fun _ _ h => measure_mono (Set.Iio_subset_Iio h)
  exact hm.measurable.comp (measurable_height l)

/-- The integral for one pair `i < j`: half the probability of an edge plus the error. -/
lemma pairInt_le (H : Hyp μ f β) {i j : Fin (n + 1)} (hij : i < j) {η u : ℝ} (hη : 0 ≤ η)
    (hf : ∀ w, u ≤ w → f w ≤ η * T (logLaw μ) w) :
    pairInt (logLaw μ) f β i j
      ≤ 2⁻¹ * (Measure.pi fun _ : Fin (n + 1) => logLaw μ) {y | IsEdge y i j ∧ y i < y j}
        + (ENNReal.ofReal (Cb β * η * Real.exp 3) *
            (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z in Set.univ, edgeFun (logLaw μ) f n i j (s, z))
          + ENNReal.ofReal (Cb β * 2 * Real.exp 3) *
            ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z in Set.Iio u, edgeFun (logLaw μ) f n i j (s, z)) := by
  have hd := sub_pos.2 (cast_lt hij)
  have hC := Cb_nonneg H.lt_half
  have mF := H.meas.ennreal_ofReal
  set lam := logLaw μ with hlam
  set X : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal ((j : ℝ) - i) *
    (ENNReal.ofReal (f (q.2 + i * q.1)) * ENNReal.ofReal (f (q.2 + j * q.1))
      * ∏ l ∈ (univ.erase i).erase j, lam (Set.Iio (q.2 + l * q.1))) with hX
  have mP : Measurable fun q : ℝ × ℝ =>
      ∏ l ∈ (univ.erase i).erase j, lam (Set.Iio (q.2 + (l : ℝ) * q.1)) :=
    Finset.measurable_fun_prod _ fun l _ => measurable_Iio_height lam (l : ℝ)
  have mX : Measurable X :=
    (((mF.comp (measurable_height (i : ℝ))).mul (mF.comp (measurable_height (j : ℝ)))).mul
      mP).const_mul (ENNReal.ofReal ((j : ℝ) - i))
  set E : ℝ × ℝ → ℝ≥0∞ := edgeFun lam f n i j with hE
  have mE : Measurable E := measurable_edgeFun lam H.meas i j
  set E' : ℝ × ℝ → ℝ≥0∞ := fun q => (Set.Iio u).indicator (fun z => E (q.1, z)) q.2 with hE'
  have mE' : Measurable E' := by
    have : E' = ({q : ℝ × ℝ | q.2 < u}).indicator E := by
      funext q
      by_cases h : q.2 < u
      · rw [Set.indicator_of_mem (show q ∈ {q : ℝ × ℝ | q.2 < u} from h)]
        simp only [hE']
        rw [Set.indicator_of_mem (Set.mem_Iio.2 h)]
      · rw [Set.indicator_of_notMem (show q ∉ {q : ℝ × ℝ | q.2 < u} from h)]
        simp only [hE']
        rw [Set.indicator_of_notMem fun h' => h (Set.mem_Iio.1 h')]
    rw [this]
    exact mE.indicator (measurableSet_lt measurable_snd measurable_const)
  set c1 := ENNReal.ofReal (Cb β * η * Real.exp 3) with hc1
  set c2 := ENNReal.ofReal (Cb β * 2 * Real.exp 3) with hc2
  -- pointwise
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ z : ℝ, ENNReal.ofReal ((j : ℝ) - i) *
      (ENNReal.ofReal (f (z + j * s)) * lineBound lam f β i j z s)
        ≤ 2⁻¹ * X (s, z) + (c1 * E (s, z) + c2 * E' (s, z)) := by
    intro s hs z
    have hs' : 0 < s := hs
    have gen : ∀ κ : ℝ, 0 ≤ κ → (∀ l : Fin (n + 1), f (z + l * s) ≤ κ * T lam (z + l * s)) →
        ENNReal.ofReal ((j : ℝ) - i) * (ENNReal.ofReal (f (z + j * s)) * lineBound lam f β i j z s)
          ≤ 2⁻¹ * X (s, z) + ENNReal.ofReal (Cb β * κ * Real.exp 3) * E (s, z) := by
      intro κ hκ h
      refine (mul_le_mul_right (mul_le_mul_right (lineBound_le H hκ i j z s h) _) _).trans
        (le_of_eq ?_)
      simp only [hX, hE, edgeFun]
      ring
    by_cases hz : z < u
    · have e : E' (s, z) = E (s, z) := Set.indicator_of_mem (Set.mem_Iio.2 hz) _
      rw [e]
      refine (gen 2 zero_le_two fun l => H.le_two_T _).trans ?_
      gcongr
      exact le_add_of_nonneg_left zero_le
    · refine (gen η hη fun l => hf _ ?_).trans ?_
      · have : 0 ≤ (l : ℝ) * s := by positivity
        linarith [not_lt.1 hz]
      · gcongr
        exact le_add_of_nonneg_right zero_le
  have mz : ∀ {G : ℝ × ℝ → ℝ≥0∞}, Measurable G → ∀ s, Measurable fun z : ℝ => G (s, z) :=
    fun hG s => hG.comp measurable_prodMk_left
  have ms : ∀ {G : ℝ × ℝ → ℝ≥0∞}, Measurable G → Measurable fun s : ℝ => ∫⁻ z : ℝ, G (s, z) :=
    fun hG => hG.lintegral_prod_right'
  have hX' : ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, X (s, z)
      ≤ (Measure.pi fun _ : Fin (n + 1) => lam) {y | IsEdge y i j ∧ y i < y j} := by
    have h := edge_integral_le lam mF (le_of_eq H.dens.symm) hij MeasurableSet.univ
    simp only [Measure.restrict_univ, Set.mem_univ, and_true] at h
    exact h
  have hEE : ∀ s, ∫⁻ z : ℝ, E' (s, z) = ∫⁻ z in Set.Iio u, E (s, z) := fun s =>
    lintegral_indicator measurableSet_Iio _
  have mEc : Measurable fun q => c1 * E q := mE.const_mul _
  calc pairInt lam f β i j
      = ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal ((j : ℝ) - i) *
          (ENNReal.ofReal (f (z + j * s)) * lineBound lam f β i j z s) := by
        unfold pairInt
        rw [abs_sub_comm, abs_of_pos hd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, (2⁻¹ * X (s, z) + (c1 * E (s, z) + c2 * E' (s, z))) :=
        setLIntegral_mono' measurableSet_Ioi fun s hs => lintegral_mono fun z => hpt s hs z
    _ = 2⁻¹ * (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, X (s, z))
        + (c1 * (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, E (s, z))
          + c2 * ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, E' (s, z)) := by
        have e : ∀ s : ℝ, ∫⁻ z : ℝ, (2⁻¹ * X (s, z) + (c1 * E (s, z) + c2 * E' (s, z)))
            = 2⁻¹ * (∫⁻ z : ℝ, X (s, z))
              + (c1 * (∫⁻ z : ℝ, E (s, z)) + c2 * ∫⁻ z : ℝ, E' (s, z)) := by
          intro s
          rw [lintegral_add_left ((mz mX s).const_mul _), lintegral_add_left ((mz mE s).const_mul _),
            lintegral_const_mul _ (mz mX s), lintegral_const_mul _ (mz mE s),
            lintegral_const_mul _ (mz mE' s)]
        simp_rw [e]
        rw [lintegral_add_left ((ms mX).const_mul _), lintegral_add_left ((ms mE).const_mul _),
          lintegral_const_mul _ (ms mX), lintegral_const_mul _ (ms mE),
          lintegral_const_mul _ (ms mE')]
    _ ≤ _ := by
        simp_rw [hEE, Measure.restrict_univ]
        gcongr

/-- **Steps 1 to 4**: the zeros in `(0, 1)`. -/
theorem four_count_le (H : Hyp μ f β) (hn : 2 ≤ n) {η u : ℝ} (hη : 0 ≤ η)
    (hf : ∀ w, u ≤ w → f w ≤ η * T (logLaw μ) w) :
    4 * ∫⁻ a, ((realZeros a ∩ Set.Ioo 0 1).ncard : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ 2 * meanPos (logLaw μ) n (fun _ _ _ => True)
        + 4 * (ENNReal.ofReal (Cb β * η * Real.exp 3) * edgeInt (logLaw μ) f n Set.univ
          + ENNReal.ofReal (Cb β * 2 * Real.exp 3) * edgeInt (logLaw μ) f n (Set.Iio u)) := by
  have h1 : ∫⁻ a, ((realZeros a ∩ Set.Ioo 0 1).ncard : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ ∑ i : Fin (n + 1), ∑ j ∈ Ioi i, pairInt (logLaw μ) f β i j := by
    refine (count_le' H hn).trans (le_of_eq ?_)
    have e : ∀ i j : Fin (n + 1), ENNReal.ofReal |(i : ℝ) - j| *
        (2⁻¹ * ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal (f (z + j * s)) *
          lineBound (logLaw μ) f β i j z s) = 2⁻¹ * pairInt (logLaw μ) f β i j := by
      intro i j
      unfold pairInt
      ring
    simp_rw [e, ← mul_sum]
    rw [sum_erase_eq (pairInt_symm _ _ _), ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have h2 : ∑ i : Fin (n + 1), ∑ j ∈ Ioi i, pairInt (logLaw μ) f β i j
      ≤ 2⁻¹ * meanPos (logLaw μ) n (fun _ _ _ => True)
        + (ENNReal.ofReal (Cb β * η * Real.exp 3) * edgeInt (logLaw μ) f n Set.univ
          + ENNReal.ofReal (Cb β * 2 * Real.exp 3) * edgeInt (logLaw μ) f n (Set.Iio u)) := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j hj =>
      pairInt_le H (mem_Ioi.1 hj) hη hf).trans ?_
    simp_rw [sum_add_distrib, ← mul_sum]
    rw [meanPos_true]
    unfold edgeInt
    refine add_le_add (mul_le_mul_right (sum_le_sum fun i _ => ?_) _) le_rfl
    exact sum_le_sum_of_subset (subset_univ _)
  refine (mul_le_mul_right (h1.trans h2) 4).trans (le_of_eq ?_)
  rw [mul_add, ← mul_assoc]
  congr 2
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-! ### All real zeros -/

lemma ofReal_expectedZeros (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    ENNReal.ofReal (expectedZeros μ n)
      = ∫⁻ a, ((realZeros a).ncard : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  have hm : Measurable fun a : Fin (n + 1) → ℝ => ((realZeros a).ncard : ℝ) :=
    (measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp measurable_ncard_realZeros
  have hi : Integrable (fun a : Fin (n + 1) → ℝ => ((realZeros a).ncard : ℝ))
      (Measure.pi fun _ : Fin (n + 1) => μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast ncard_realZeros_le a
  unfold expectedZeros
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun a => Nat.cast_nonneg _)]
  exact lintegral_congr fun a => ENNReal.ofReal_natCast _

open Reduction in
/-- The four intervals `(0, 1)`, `(1, ∞)`, `(-1, 0)`, `(-∞, -1)` contribute the same. -/
lemma lintegral_ncard_le_four (H : Hyp μ f β) (n : ℕ) :
    ∫⁻ a, ((realZeros a).ncard : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ 4 * ∫⁻ a, ((realZeros a ∩ Set.Ioo 0 1).ncard : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  have : NullSingletonClass μ := ⟨H.singleton⟩
  have : μ.IsNegInvariant := ⟨H.symm⟩
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hP
  have hA := measurePreserving_alt (n := n) μ
  have hR := measurePreserving_rev (n := n) μ
  have hRA := hR.comp hA
  set N : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun a => zeroMeasure a (Set.Ioo 0 1) with hN
  have mN : Measurable N := (Measure.measurable_coe measurableSet_Ioo).comp measurable_zeroMeasure
  have hN' : ∀ {a : Fin (n + 1) → ℝ}, a 0 ≠ 0 →
      ((realZeros a ∩ Set.Ioo 0 1).ncard : ℝ≥0∞) = N a := fun {a} ha =>
    (zeroMeasure_apply (fun h => ha (by rw [h]; rfl)) measurableSet_Ioo).symm
  have hae : ∀ᵐ a ∂P, NoRel a := ae_noRel (n := n) μ
  have e0 : ∫⁻ a, ((realZeros a ∩ Set.Ioo 0 1).ncard : ℝ≥0∞) ∂P = ∫⁻ a, N a ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with a ha
    exact hN' (ha.ne_zero 0)
  rw [e0]
  calc ∫⁻ a, ((realZeros a).ncard : ℝ≥0∞) ∂P
      ≤ ∫⁻ a, (N a + N (fun l => a (Fin.rev l)) + N (alt a) + N (fun l => alt a (Fin.rev l))) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with a ha
        rw [← hN' (ha.ne_zero 0), ← hN' (ha.rev.ne_zero 0), ← hN' (ha.alt.ne_zero 0),
          ← hN' (ha.alt.rev.ne_zero 0)]
        exact_mod_cast Gauss.ncard_le_four ha
    _ = ∫⁻ a, N a ∂P + ∫⁻ a, N (fun l => a (Fin.rev l)) ∂P + ∫⁻ a, N (alt a) ∂P
        + ∫⁻ a, N (fun l => alt a (Fin.rev l)) ∂P := by
        have m1 : Measurable fun a : Fin (n + 1) → ℝ => N fun l => a (Fin.rev l) :=
          mN.comp hR.measurable
        have m2 : Measurable fun a : Fin (n + 1) → ℝ => N (alt a) := mN.comp hA.measurable
        have m3 : Measurable fun a : Fin (n + 1) → ℝ => N a + N fun l => a (Fin.rev l) := mN.add m1
        have m4 : Measurable fun a : Fin (n + 1) → ℝ =>
            N a + N (fun l => a (Fin.rev l)) + N (alt a) := m3.add m2
        rw [lintegral_add_left m4, lintegral_add_left m3, lintegral_add_left mN]
    _ = 4 * ∫⁻ a, N a ∂P := by
        have e1 : ∫⁻ a, N (fun l => a (Fin.rev l)) ∂P = ∫⁻ a, N a ∂P := hR.lintegral_comp mN
        have e2 : ∫⁻ a, N (alt a) ∂P = ∫⁻ a, N a ∂P := hA.lintegral_comp mN
        have e3 : ∫⁻ a, N (fun l => alt a (Fin.rev l)) ∂P = ∫⁻ a, N a ∂P := hRA.lintegral_comp mN
        rw [e1, e2, e3]
        ring

/-- The bound for every degree, with explicit constants. -/
theorem expectedZeros_le_explicit (H : Hyp μ f β) (hn : 2 ≤ n) {η u : ℝ} (hη : 0 ≤ η)
    (hf : ∀ w, u ≤ w → f w ≤ η * T (logLaw μ) w) :
    expectedZeros μ n ≤ expectedEdges (logLaw μ) n
      + 8 * Cb β * Real.exp 3 / pr ^ 2 * η * Real.log (n + 2)
      + 16 * Cb β * Real.exp 3 / pr ^ 3 / T (logLaw μ) u := by
  have hT := H.T_pos u
  have hp := pr_pos
  have hC := Cb_nonneg H.lt_half
  have h0 := H.logLaw_singleton
  have hlog : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hE : 0 ≤ expectedEdges (logLaw μ) n := integral_nonneg fun y => Nat.cast_nonneg _
  have h1 := (lintegral_ncard_le_four H n).trans (four_count_le H hn hη hf)
  rw [← ofReal_expectedZeros] at h1
  have h2 := edgeInt_univ_le (n := n) (logLaw μ) H.meas H.dens h0
  have h3 := edgeInt_Iio_le (n := n) (logLaw μ) H.meas H.dens h0 hT
  have e1 : (2 : ℝ≥0∞) / ENNReal.ofReal (pr * T (logLaw μ) u)
      = ENNReal.ofReal (2 / (pr * T (logLaw μ) u)) := by
    rw [ENNReal.ofReal_div_of_pos (mul_pos hp hT), ENNReal.ofReal_ofNat]
  rw [e1] at h3
  have h4 : ENNReal.ofReal (expectedZeros μ n) ≤ ENNReal.ofReal (expectedEdges (logLaw μ) n)
      + 4 * (ENNReal.ofReal (Cb β * η * Real.exp 3) *
          (ENNReal.ofReal (1 / pr ^ 2) * ENNReal.ofReal (2 * Real.log (n + 2)))
        + ENNReal.ofReal (Cb β * 2 * Real.exp 3) *
          (ENNReal.ofReal (1 / pr ^ 2) * ENNReal.ofReal (2 / (pr * T (logLaw μ) u)))) := by
    refine h1.trans (add_le_add (two_meanPos_le _ n) ?_)
    gcongr
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hE (by positivity)] at h4
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  refine h5.trans (le_of_eq ?_)
  have := hT.ne'
  have := hp.ne'
  field_simp
  ring

/-! ### Theorem D -/

/-- **Theorem D** of the supplement. An atom of `a` at `0` is excluded by `hf`, since `Real.log 0 = 0`. -/
theorem expectedZeros_le_expectedEdges (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : μ.map (fun x => -x) = μ) {f : ℝ → ℝ}
    (hf0 : ∀ u, 0 ≤ f u) (hfm : Measurable f)
    (hf : μ.map (fun x => Real.log |x|) = volume.withDensity fun u => ENNReal.ofReal (f u))
    (hi : Tendsto (fun u => f u / T (μ.map fun x => Real.log |x|) u) atTop (𝓝 0))
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) (hii : Monotone fun u => Real.exp (β * u) * f u) :
    ∃ e : ℕ → ℝ, e =o[atTop] (fun n : ℕ => Real.log n) ∧
      ∀ n, expectedZeros μ n ≤ expectedEdges (μ.map fun x => Real.log |x|) n + e n := by
  have H : Hyp μ f β := ⟨hsymm, hf0, hfm, hf, hβ, hβ', hii⟩
  refine ⟨fun n => max (expectedZeros μ n - expectedEdges (logLaw μ) n) 0, ?_, fun n => ?_⟩
  swap
  · have := le_max_left (expectedZeros μ n - expectedEdges (logLaw μ) n) 0
    change _ ≤ expectedEdges (logLaw μ) n + _
    linarith
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set A := 8 * Cb β * Real.exp 3 / pr ^ 2 with hA
  have hA0 : 0 ≤ A := by
    have := Cb_nonneg hβ'
    have := pr_pos
    positivity
  set η := c / (4 * (A + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨u, hu⟩ := eventually_atTop.1 (hi.eventually (gt_mem_nhds hη0))
  have hf' : ∀ w, u ≤ w → f w ≤ η * T (logLaw μ) w := fun w hw =>
    ((div_lt_iff₀ (H.T_pos w)).1 (hu w hw)).le
  set K := 16 * Cb β * Real.exp 3 / pr ^ 3 / T (logLaw μ) u with hK
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (2 * K / c), eventually_ge_atTop 2] with n h1 h2
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg hl0]
  refine max_le ?_ (mul_nonneg hc.le hl0)
  have h3 := expectedZeros_le_explicit H h2 hη0.le hf'
  rw [← hA, ← hK] at h3
  have h4 : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log n := by
    rw [← Real.log_rpow (by linarith) 2]
    refine Real.log_le_log (by linarith) ?_
    rw [Real.rpow_two]
    nlinarith
  have h5 : A * η * Real.log (n + 2) ≤ c / 2 * Real.log n := by
    have h6 : A * η ≤ c / 4 := by
      rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc A * η * Real.log (n + 2) ≤ A * η * (2 * Real.log n) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hA0 hη0.le)
      _ ≤ c / 4 * (2 * Real.log n) := mul_le_mul_of_nonneg_right h6 (by linarith)
      _ = _ := by ring
  have h7 : K ≤ c / 2 * Real.log n := by
    rw [div_le_iff₀ hc] at h1
    linarith
  linarith

/-- The last claim of Theorem D: the lower limit of `E N / log n` is at most `1`. -/
theorem liminf_expectedZeros_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : μ.map (fun x => -x) = μ) {f : ℝ → ℝ}
    (hf0 : ∀ u, 0 ≤ f u) (hfm : Measurable f)
    (hf : μ.map (fun x => Real.log |x|) = volume.withDensity fun u => ENNReal.ofReal (f u))
    (hi : Tendsto (fun u => f u / T (μ.map fun x => Real.log |x|) u) atTop (𝓝 0))
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) (hii : Monotone fun u => Real.exp (β * u) * f u) :
    liminf (fun n : ℕ => ((expectedZeros μ n / Real.log n : ℝ) : EReal)) atTop ≤ 1 := by
  have H : Hyp μ f β := ⟨hsymm, hf0, hfm, hf, hβ, hβ', hii⟩
  obtain ⟨e, he, hle⟩ := expectedZeros_le_expectedEdges μ hsymm hf0 hfm hf hi hβ hβ' hii
  have hC := liminf_expectedEdges_le (logLaw μ) fun u => by
    have h := H.T_pos u
    rw [← ENNReal.ofReal_pos, ofReal_T] at h
    exact h
  by_contra hc
  obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hc)
  have h1' : 1 < r := by exact_mod_cast h1
  have hδ : 0 < (r - 1) / 2 := by linarith
  have h3 := eventually_lt_of_lt_liminf h2
  have h4 := (Asymptotics.isLittleO_iff.1 he) hδ
  have h5 : ((1 + (r - 1) / 2 : ℝ) : EReal)
      ≤ liminf (fun n : ℕ => ((expectedEdges (logLaw μ) n / Real.log n : ℝ) : EReal)) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h3, h4, eventually_ge_atTop 2] with n h3 h4 hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have h6 : r < expectedZeros μ n / Real.log n := by exact_mod_cast h3
    rw [lt_div_iff₀ hl] at h6
    rw [Real.norm_of_nonneg hl.le] at h4
    have h7 := (le_abs_self (e n)).trans h4
    have h8 : expectedZeros μ n ≤ expectedEdges (logLaw μ) n + e n := hle n
    refine EReal.coe_le_coe_iff.2 ?_
    rw [le_div_iff₀ hl]
    linarith
  have h9 : ((1 + (r - 1) / 2 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) := h5.trans (by simpa using hC)
  have := EReal.coe_le_coe_iff.1 h9
  linarith

/-- **Theorem D with multiplicity**, as the supplement defines `N`: both claims. -/
theorem theoremD_roots (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : μ.map (fun x => -x) = μ) {f : ℝ → ℝ}
    (hf0 : ∀ u, 0 ≤ f u) (hfm : Measurable f)
    (hf : μ.map (fun x => Real.log |x|) = volume.withDensity fun u => ENNReal.ofReal (f u))
    (hi : Tendsto (fun u => f u / T (μ.map fun x => Real.log |x|) u) atTop (𝓝 0))
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) (hii : Monotone fun u => Real.exp (β * u) * f u) :
    (∃ e : ℕ → ℝ, e =o[atTop] (fun n : ℕ => Real.log n) ∧
      ∀ n, ∫ a : Fin (n + 1) → ℝ, ((∑ l : Fin (n + 1),
        Polynomial.C (a l) * Polynomial.X ^ (l : ℕ)).roots.card : ℝ) ∂(Measure.pi fun _ => μ)
          ≤ expectedEdges (μ.map fun x => Real.log |x|) n + e n) ∧
    liminf (fun n : ℕ => (((∫ a : Fin (n + 1) → ℝ, ((∑ l : Fin (n + 1),
        Polynomial.C (a l) * Polynomial.X ^ (l : ℕ)).roots.card : ℝ) ∂(Measure.pi fun _ => μ))
          / Real.log n : ℝ) : EReal)) atTop ≤ 1 := by
  have H : Hyp μ f β := ⟨hsymm, hf0, hfm, hf, hβ, hβ', hii⟩
  simp_rw [integral_card_roots_eq μ H.singleton]
  exact ⟨expectedZeros_le_expectedEdges μ hsymm hf0 hfm hf hi hβ hβ' hii,
    liminf_expectedZeros_le μ hsymm hf0 hfm hf hi hβ hβ' hii⟩

end Shepp.Hull
