import Shepp.TheoremD.Intercept
import Shepp.Hull.MainEstimate

/-!
# The integral over all lines

Lines are given by their intercept `z` and slope `s`, so the height at `l` is `z + l * s`.
`edge_integral_le`: the integral of `(j - i) g(z+is) g(z+js) ∏ ν(Iio (z+ls))` over `s > 0`, `z ∈ A` is
at most the probability of a rising edge `(i, j)` with intercept in `A`. With the law
`p • lam + (1 - p) • δ_{-m}` this bounds the integrals with the factor `exp (-Λ / 2)`.
-/

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace Shepp.Hull

variable {n : ℕ}

theorem lintegral_shear {Ψ : ℝ × ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ∫⁻ s : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal d * Ψ (z + a * s, z + (a + d) * s)
      = ∫⁻ v : ℝ, ∫⁻ w : ℝ, Ψ (v, w) := by
  have h1 : ∀ s : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal d * Ψ (z + a * s, z + (a + d) * s)
      = ∫⁻ v : ℝ, ENNReal.ofReal d * Ψ (v, v + d * s) := by
    intro s
    rw [← lintegral_add_right_eq_self (fun v : ℝ => ENNReal.ofReal d * Ψ (v, v + d * s)) (a * s)]
    refine lintegral_congr fun z => ?_
    rw [show z + (a + d) * s = z + a * s + d * s by ring]
  simp_rw [h1]
  have m1 : Measurable (Function.uncurry fun s v : ℝ => ENNReal.ofReal d * Ψ (v, v + d * s)) := by
    refine Measurable.const_mul (hΨ.comp (measurable_snd.prodMk ?_)) _
    exact measurable_snd.add (measurable_fst.const_mul d)
  rw [lintegral_lintegral_swap m1.aemeasurable]
  refine lintegral_congr fun v => ?_
  have m2 : Measurable fun w : ℝ => Ψ (v, v + w) :=
    hΨ.comp (measurable_const.prodMk (measurable_const_add v))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left_eq_self (fun w : ℝ => Ψ (v, w)) v]
  conv_rhs => rw [← Real.smul_map_volume_mul_left hd.ne', lintegral_smul_measure,
    lintegral_map m2 (measurable_const_mul d), abs_of_pos hd]
  rfl

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- `prob_two_coords` with strict inequalities. -/
theorem prob_two_coords_lt {i j : Fin (n + 1)} (hij : i ≠ j) {R : Set (ℝ × ℝ)}
    (hR : MeasurableSet R) {g : Fin (n + 1) → ℝ × ℝ → ℝ} (hg : ∀ l, Measurable (g l)) :
    (Measure.pi fun _ : Fin (n + 1) => ν)
        {y | (y i, y j) ∈ R ∧ ∀ l, l ≠ i → l ≠ j → y l < g l (y i, y j)}
      = ∫⁻ z in R, ∏ l ∈ (univ.erase i).erase j, ν (Set.Iio (g l z)) ∂(ν.prod ν) := by
  classical
  set A : Set (Fin (n + 1) → ℝ) :=
    {y | (y i, y j) ∈ R ∧ ∀ l, l ≠ i → l ≠ j → y l < g l (y i, y j)} with hA
  set s : Finset (Fin (n + 1)) := (univ.erase i).erase j with hs
  have mp : Measurable fun y : Fin (n + 1) → ℝ => (y i, y j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have mA : MeasurableSet A := by
    have e : A = (fun y : Fin (n + 1) → ℝ => (y i, y j)) ⁻¹' R ∩
        ⋂ l, ⋂ _ : l ≠ i, ⋂ _ : l ≠ j, {y | y l < g l (y i, y j)} := by
      ext y; simp [hA]
    rw [e]
    exact (mp hR).inter (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply l) ((hg l).comp mp))
  have mf : Measurable (A.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞)) := measurable_one.indicator mA
  have his : i ∉ s := by simp [hs]
  have hjs : j ∉ s := by simp [hs]
  have hins : insert i (insert j s) = univ := by
    rw [hs, insert_erase (mem_erase.2 ⟨hij.symm, mem_univ j⟩), insert_erase (mem_univ i)]
  have hi' : i ∉ insert j s := by simp [hij, his]
  have hmem : ∀ l : s, (l : Fin (n + 1)) ≠ i ∧ (l : Fin (n + 1)) ≠ j := fun l =>
    ⟨fun e => his (e ▸ l.2), fun e => hjs (e ▸ l.2)⟩
  have inner : ∀ v w : ℝ, lmarginal (fun _ => ν) s (A.indicator 1)
      (Function.update (Function.update (0 : Fin (n + 1) → ℝ) i v) j w)
        = R.indicator (fun z => ∏ l ∈ s, ν (Set.Iio (g l z))) (v, w) := by
    intro v w
    set x := Function.update (Function.update (0 : Fin (n + 1) → ℝ) i v) j w with hx
    have xi : x i = v := by rw [hx, Function.update_of_ne hij, Function.update_self]
    have xj : x j = w := by rw [hx, Function.update_self]
    have ui : ∀ y : s → ℝ, Function.updateFinset x s y i = v := fun y => by
      rw [Function.updateFinset, dite_eq_right his, xi]
    have uj : ∀ y : s → ℝ, Function.updateFinset x s y j = w := fun y => by
      rw [Function.updateFinset, dite_eq_right hjs, xj]
    have ul : ∀ (y : s → ℝ) (l : s), Function.updateFinset x s y l = y l := fun y l => by
      rw [Function.updateFinset, dite_eq_left l.2]
    by_cases hz : (v, w) ∈ R
    · rw [Set.indicator_of_mem hz]
      have e : ∀ y : s → ℝ, A.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) (Function.updateFinset x s y)
          = (Set.pi Set.univ fun l : s => Set.Iio (g l (v, w))).indicator 1 y := by
        intro y
        have h : Function.updateFinset x s y ∈ A ↔
            y ∈ Set.pi Set.univ fun l : s => Set.Iio (g l (v, w)) := by
          simp only [hA, Set.mem_ofPred_eq, ui, uj, hz, true_and, Set.mem_pi, Set.mem_univ,
            true_imp_iff, Set.mem_Iio]
          constructor
          · intro h l
            have := h l (hmem l).1 (hmem l).2
            rwa [ul] at this
          · intro h l h1 h2
            have hl : l ∈ s := by simp [hs, h1, h2]
            have := h ⟨l, hl⟩
            rw [ul y ⟨l, hl⟩]
            exact this
        by_cases h1 : Function.updateFinset x s y ∈ A
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (h.1 h1)]; rfl
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h2 => h1 (h.2 h2)]
      unfold lmarginal
      simp_rw [e]
      rw [lintegral_indicator_one (MeasurableSet.univ_pi fun l => measurableSet_Iio),
        Measure.pi_pi]
      exact prod_coe_sort s fun l => ν (Set.Iio (g l (v, w)))
    · rw [Set.indicator_of_notMem hz]
      have e : ∀ y : s → ℝ, A.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) (Function.updateFinset x s y)
          = 0 := by
        intro y
        refine Set.indicator_of_notMem (fun h => hz ?_) _
        have := h.1
        rwa [ui, uj] at this
      unfold lmarginal
      simp_rw [e]
      exact lintegral_zero
  have mG : Measurable (R.indicator fun z => ∏ l ∈ s, ν (Set.Iio (g l z))) := by
    refine Measurable.indicator (Finset.measurable_fun_prod _ fun l _ => ?_) hR
    have hm : Monotone fun x : ℝ => ν (Set.Iio x) := fun _ _ h => measure_mono (Set.Iio_subset_Iio h)
    exact hm.measurable.comp (hg l)
  calc (Measure.pi fun _ : Fin (n + 1) => ν) A
      = ∫⁻ y, A.indicator 1 y ∂(Measure.pi fun _ : Fin (n + 1) => ν) :=
        (lintegral_indicator_one mA).symm
    _ = lmarginal (fun _ => ν) univ (A.indicator 1) 0 := lintegral_eq_lmarginal_univ 0
    _ = ∫⁻ v, ∫⁻ w, R.indicator (fun z => ∏ l ∈ s, ν (Set.Iio (g l z))) (v, w) ∂ν ∂ν := by
        rw [← hins, lmarginal_insert _ mf hi']
        refine lintegral_congr fun v => ?_
        rw [lmarginal_insert _ mf hjs]
        exact lintegral_congr fun w => inner v w
    _ = ∫⁻ z, R.indicator (fun z => ∏ l ∈ s, ν (Set.Iio (g l z))) z ∂(ν.prod ν) :=
        (lintegral_prod _ mG.aemeasurable).symm
    _ = _ := lintegral_indicator hR _

/-- The integral over the lines through two of the points is at most the probability of an edge. -/
theorem edge_integral_le {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hν : volume.withDensity g ≤ ν)
    {i j : Fin (n + 1)} (hij : i < j) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z in A, ENNReal.ofReal ((j : ℝ) - i) * (g (z + i * s) * g (z + j * s)
        * ∏ l ∈ (univ.erase i).erase j, ν (Set.Iio (z + l * s)))
      ≤ (Measure.pi fun _ : Fin (n + 1) => ν) {y | IsEdge y i j ∧ y i < y j ∧ line y i j 0 ∈ A} := by
  have hd := sub_pos.2 (cast_lt hij)
  set L : ℝ → ℝ × ℝ → ℝ := fun x q => q.1 + (q.2 - q.1) / ((j : ℝ) - i) * (x - i) with hL
  have mL : ∀ x, Measurable (L x) := fun x =>
    measurable_fst.add (((measurable_snd.sub measurable_fst).div_const _).mul_const _)
  set R : Set (ℝ × ℝ) := {q | q.1 < q.2} ∩ {q | L 0 q ∈ A} with hR
  have mR : MeasurableSet R := (measurableSet_lt measurable_fst measurable_snd).inter (mL 0 hA)
  set Φ : ℝ × ℝ → ℝ≥0∞ := R.indicator fun q => ∏ l ∈ (univ.erase i).erase j, ν (Set.Iio (L l q))
    with hΦ
  have mΦ : Measurable Φ := by
    refine Measurable.indicator (Finset.measurable_fun_prod _ fun l _ => ?_) mR
    have hm : Monotone fun x : ℝ => ν (Set.Iio x) := fun _ _ h => measure_mono (Set.Iio_subset_Iio h)
    exact hm.measurable.comp (mL l)
  set Ψ : ℝ × ℝ → ℝ≥0∞ := fun q => g q.1 * (g q.2 * Φ q) with hΨ
  have mΨ : Measurable Ψ :=
    (hg.comp measurable_fst).mul ((hg.comp measurable_snd).mul mΦ)
  have e1 : ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z in A, ENNReal.ofReal ((j : ℝ) - i) *
      (g (z + i * s) * g (z + j * s) * ∏ l ∈ (univ.erase i).erase j, ν (Set.Iio (z + l * s)))
        = ∫⁻ s : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal ((j : ℝ) - i) *
          Ψ (z + i * s, z + ((i : ℝ) + ((j : ℝ) - i)) * s) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    have hL' : ∀ x z : ℝ, L x (z + i * s, z + ((i : ℝ) + ((j : ℝ) - i)) * s) = z + x * s := by
      intro x z
      simp only [hL]
      rw [show z + ((i : ℝ) + ((j : ℝ) - i)) * s - (z + i * s) = ((j : ℝ) - i) * s by ring,
        mul_div_cancel_left₀ _ hd.ne']
      ring
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hs), ← lintegral_indicator hA]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ A
      · have hm : (z + i * s, z + ((i : ℝ) + ((j : ℝ) - i)) * s) ∈ R := by
          refine ⟨?_, ?_⟩
          · change z + i * s < z + ((i : ℝ) + ((j : ℝ) - i)) * s
            nlinarith [mul_pos hd hs]
          · change L 0 _ ∈ A
            rw [hL', zero_mul, add_zero]; exact hz
        simp only [Set.indicator_of_mem hz, hΨ, hΦ, Set.indicator_of_mem hm, hL']
        rw [show (i : ℝ) + ((j : ℝ) - i) = j by ring]
        ring
      · have hm : (z + i * s, z + ((i : ℝ) + ((j : ℝ) - i)) * s) ∉ R := by
          intro h
          have h2 : L 0 _ ∈ A := h.2
          rw [hL', zero_mul, add_zero] at h2
          exact hz h2
        simp only [Set.indicator_of_notMem hz, hΨ, hΦ, Set.indicator_of_notMem hm, mul_zero]
    · rw [Set.indicator_of_notMem (fun h => hs h)]
      refine (lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun z => ?_)).symm
      have hm : (z + i * s, z + ((i : ℝ) + ((j : ℝ) - i)) * s) ∉ R := by
        intro h
        have h1 : z + i * s < z + ((i : ℝ) + ((j : ℝ) - i)) * s := h.1
        have := mul_nonneg hd.le (neg_nonneg.2 (not_lt.1 hs))
        nlinarith
      simp only [hΨ, hΦ, Set.indicator_of_notMem hm, mul_zero, Pi.zero_apply]
  rw [e1, lintegral_shear mΨ _ hd]
  have e2 : ∫⁻ v : ℝ, ∫⁻ w : ℝ, Ψ (v, w)
      = ∫⁻ v, ∫⁻ w, Φ (v, w) ∂(volume.withDensity g) ∂(volume.withDensity g) := by
    have m3 : Measurable fun v : ℝ => ∫⁻ w, Φ (v, w) ∂(volume.withDensity g) :=
      mΦ.lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul _ hg m3]
    refine lintegral_congr fun v => ?_
    have m4 : Measurable fun w : ℝ => Φ (v, w) := mΦ.comp measurable_prodMk_left
    rw [Pi.mul_apply, lintegral_withDensity_eq_lintegral_mul _ hg m4]
    simp only [hΨ, Pi.mul_apply]
    exact lintegral_const_mul _ (hg.mul m4)
  rw [e2]
  calc ∫⁻ v, ∫⁻ w, Φ (v, w) ∂(volume.withDensity g) ∂(volume.withDensity g)
      ≤ ∫⁻ v, ∫⁻ w, Φ (v, w) ∂ν ∂ν := lintegral_mono' hν fun v => lintegral_mono' hν le_rfl
    _ = ∫⁻ q, Φ q ∂(ν.prod ν) := (lintegral_prod _ mΦ.aemeasurable).symm
    _ = _ := lintegral_indicator mR _
    _ = _ := (prob_two_coords_lt ν hij.ne mR fun l => mL l).symm
    _ ≤ _ := by
      refine measure_mono fun y hy => ?_
      obtain ⟨⟨h1, h2⟩, h3⟩ := hy
      have h1' : y i < y j := h1
      refine ⟨⟨hij, fun l => ?_⟩, h1', h2⟩
      by_cases hli : l = i
      · subst hli; simp [hij.le]
      by_cases hlj : l = j
      · subst hlj; simp [hij.le]
      have h4 : y l < y i + (y j - y i) / ((j : ℝ) - i) * (l - i) := h3 l hli hlj
      rw [div_mul_eq_mul_div, ← sub_lt_iff_lt_add', lt_div_iff₀ hd] at h4
      exact ⟨h4.le, fun e => absurd e h4.ne⟩

/-! ### The integrals with the factor `exp (-Λ / 2)` -/

/-- The probability of a height being retained. -/
noncomputable def pr : ℝ := 1 - Real.exp (-(1 / 2))

lemma pr_pos : 0 < pr := by
  unfold pr
  have : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  linarith

lemma pr_lt_one : pr < 1 := by
  unfold pr
  linarith [Real.exp_pos (-(1 / 2))]

lemma exp_half_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp (-t / 2) ≤ 1 - pr * t := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(1 / 2) : ℝ))
    (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [show t * -(1 / 2) = -t / 2 by ring] at h
  unfold pr
  linarith

variable (lam : Measure ℝ) [IsProbabilityMeasure lam]

/-- The law `lam`, retained with probability `pr`; the other heights are put at `-m`. -/
noncomputable def nu (m : ℝ) : Measure ℝ :=
  ENNReal.ofReal pr • lam + ENNReal.ofReal (1 - pr) • Measure.dirac (-m)

instance (m : ℝ) : IsProbabilityMeasure (nu lam m) := ⟨by
  simp only [nu, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add pr_pos.le (sub_nonneg.2 pr_lt_one.le)]
  simp⟩

lemma le_nu_Iio (h0 : ∀ x, lam {x} = 0) {m w : ℝ} (hw : -m < w) :
    ENNReal.ofReal (Real.exp (-T lam w / 2)) ≤ nu lam m (Set.Iio w) := by
  have h1 : lam (Set.Iio w) = ENNReal.ofReal (1 - T lam w) := by
    rw [← measure_Iic, ← Set.Iio_union_right]
    refine le_antisymm (measure_mono Set.subset_union_left) ?_
    refine (measure_union_le _ _).trans ?_
    rw [h0, add_zero]
  have hT := T_le_one lam w
  simp only [nu, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_mem (Set.mem_Iio.2 hw),
    Pi.one_apply, mul_one, ← ENNReal.ofReal_mul pr_pos.le,
    ← ENNReal.ofReal_add (mul_nonneg pr_pos.le (by linarith)) (sub_nonneg.2 pr_lt_one.le)]
  refine ENNReal.ofReal_le_ofReal ((exp_half_le (T_nonneg lam w) hT).trans (le_of_eq ?_))
  ring

variable (f : ℝ → ℝ)

/-- The integrand for one pair. -/
noncomputable def edgeFun (n : ℕ) (i j : Fin (n + 1)) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((j : ℝ) - i) * (ENNReal.ofReal (f (q.2 + i * q.1)) * ENNReal.ofReal (f (q.2 + j * q.1))
    * ENNReal.ofReal (Real.exp (-(∑ l : Fin (n + 1), T lam (q.2 + l * q.1)) / 2)))

/-- The left side of the crude bound, for lines with positive slope and intercept in `A`. -/
noncomputable def edgeInt (n : ℕ) (A : Set ℝ) : ℝ≥0∞ :=
  ∑ i : Fin (n + 1), ∑ j ∈ Ioi i, ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z in A, edgeFun lam f n i j (s, z)

variable {f}

lemma measurable_T : Measurable (T lam) := (T_antitone lam).measurable

lemma measurable_height (l : ℝ) : Measurable fun q : ℝ × ℝ => q.2 + l * q.1 :=
  measurable_snd.add (measurable_fst.const_mul l)

lemma measurable_edgeFun (hfm : Measurable f) (i j : Fin (n + 1)) :
    Measurable (edgeFun lam f n i j) := by
  unfold edgeFun
  refine Measurable.const_mul (((hfm.comp (measurable_height _)).ennreal_ofReal.mul
    (hfm.comp (measurable_height _)).ennreal_ofReal).mul ?_) _
  refine (Real.measurable_exp.comp ((Measurable.neg ?_).div_const 2)).ennreal_ofReal
  have h : ∀ l : Fin (n + 1), Measurable fun q : ℝ × ℝ => T lam (q.2 + l * q.1) := fun l =>
    (measurable_T lam).comp (measurable_height (l : ℝ))
  exact Finset.measurable_fun_sum univ fun l _ => h l

lemma edgeInt_tendsto (hfm : Measurable f) {A : Set ℝ} (hA : MeasurableSet A) :
    Tendsto (fun m : ℕ => edgeInt lam f n (A ∩ Set.Ioi (-(m : ℝ)))) atTop (𝓝 (edgeInt lam f n A)) := by
  unfold edgeInt
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  set κ : Measure (ℝ × ℝ) := (volume.prod volume).withDensity (edgeFun lam f n i j) with hκ
  have e : ∀ B : Set ℝ, MeasurableSet B →
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ z in B, edgeFun lam f n i j (s, z) = κ (Set.Ioi 0 ×ˢ B) := by
    intro B hB
    rw [hκ, withDensity_apply _ (measurableSet_Ioi.prod hB), ← Measure.prod_restrict,
      lintegral_prod _ (measurable_edgeFun lam hfm i j).aemeasurable]
  rw [e A hA]
  simp_rw [fun m : ℕ => e (A ∩ Set.Ioi (-(m : ℝ))) (hA.inter measurableSet_Ioi)]
  have hU : Set.Ioi (0 : ℝ) ×ˢ A = ⋃ m : ℕ, Set.Ioi (0 : ℝ) ×ˢ (A ∩ Set.Ioi (-(m : ℝ))) := by
    ext ⟨s, z⟩
    simp only [Set.mem_prod, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (-z)
      exact ⟨m, h1, h2, by linarith⟩
    · rintro ⟨m, h1, h2, -⟩
      exact ⟨h1, h2⟩
  rw [hU]
  refine tendsto_measure_iUnion_atTop fun m m' h => ?_
  refine Set.prod_mono le_rfl (Set.inter_subset_inter_right _ (Set.Ioi_subset_Ioi ?_))
  have : (m : ℝ) ≤ m' := by exact_mod_cast h
  linarith

lemma edgeInt_inter_le (hfm : Measurable f)
    (hf : lam = volume.withDensity fun u => ENNReal.ofReal (f u)) (h0 : ∀ x, lam {x} = 0)
    {A : Set ℝ} (hA : MeasurableSet A) (m : ℝ) :
    edgeInt lam f n (A ∩ Set.Ioi (-m)) ≤ ENNReal.ofReal (1 / pr ^ 2) *
      meanPos (nu lam m) n (fun i j y => line y i j 0 ∈ A ∩ Set.Ioi (-m)) := by
  have hc : ENNReal.ofReal (1 / pr ^ 2) * (ENNReal.ofReal pr * ENNReal.ofReal pr) = 1 := by
    rw [← ENNReal.ofReal_mul pr_pos.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    have := pr_pos.ne'
    field_simp
  set g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal pr * ENNReal.ofReal (f u) with hg
  have mg : Measurable g := hfm.ennreal_ofReal.const_mul _
  have hν : volume.withDensity g ≤ nu lam m := by
    have : volume.withDensity g = ENNReal.ofReal pr • lam := by
      conv_rhs => rw [hf]
      exact withDensity_smul _ hfm.ennreal_ofReal
    rw [this]
    exact Measure.le_add_right le_rfl
  have mB : MeasurableSet (A ∩ Set.Ioi (-m)) := hA.inter measurableSet_Ioi
  unfold edgeInt meanPos
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (Ioi i)))
  refine sum_le_sum fun j hj => ?_
  have hij : i < j := mem_Ioi.1 hj
  refine le_trans ?_ (mul_le_mul_right (edge_integral_le (nu lam m) mg hν hij mB) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' mB fun z hz => ?_
  have hs' : 0 < s := hs
  have hz' : -m < z := hz.2
  have h1 : ENNReal.ofReal (Real.exp (-(∑ l : Fin (n + 1), T lam (z + l * s)) / 2))
      ≤ ∏ l ∈ (univ.erase i).erase j, nu lam m (Set.Iio (z + l * s)) := by
    refine le_trans ?_ (Finset.prod_le_prod fun l _ => le_nu_Iio lam h0 (m := m) (w := z + l * s) ?_)
    · rw [← ENNReal.ofReal_prod_of_nonneg fun l _ => (Real.exp_pos _).le, ← Real.exp_sum]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [← sum_div, sum_neg_distrib]
      have := sum_le_sum_of_subset_of_nonneg ((erase_subset j _).trans (erase_subset i univ))
        fun l _ _ => T_nonneg lam (z + (l : Fin (n + 1)) * s)
      linarith
    · have : 0 ≤ (l : ℝ) * s := by positivity
      linarith
  calc edgeFun lam f n i j (s, z)
      = ENNReal.ofReal (1 / pr ^ 2) * (ENNReal.ofReal pr * ENNReal.ofReal pr)
          * edgeFun lam f n i j (s, z) := by rw [hc, one_mul]
    _ = ENNReal.ofReal (1 / pr ^ 2) * (ENNReal.ofReal ((j : ℝ) - i) * (g (z + i * s) * g (z + j * s)
          * ENNReal.ofReal (Real.exp (-(∑ l : Fin (n + 1), T lam (z + l * s)) / 2)))) := by
        simp only [edgeFun, hg]; ring
    _ ≤ _ := by gcongr

lemma line_zero_lt {y : Fin (n + 1) → ℝ} {i j : Fin (n + 1)} (h : IsEdge y i j) (hp : y i < y j) :
    line y i j 0 < y j := by
  have hd := sub_pos.2 (cast_lt h.1)
  have hs := div_pos (sub_pos.2 hp) hd
  unfold line
  have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- All lines. -/
theorem edgeInt_univ_le (hfm : Measurable f)
    (hf : lam = volume.withDensity fun u => ENNReal.ofReal (f u)) (h0 : ∀ x, lam {x} = 0) :
    edgeInt lam f n Set.univ
      ≤ ENNReal.ofReal (1 / pr ^ 2) * ENNReal.ofReal (2 * Real.log (n + 2)) := by
  refine le_of_tendsto' (edgeInt_tendsto lam hfm MeasurableSet.univ) fun m => ?_
  refine (edgeInt_inter_le lam hfm hf h0 MeasurableSet.univ m).trans (mul_le_mul_right ?_ _)
  refine le_trans ?_ (meanPos_above (nu lam m) (-(m : ℝ)))
  unfold meanPos
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => measure_mono fun y hy => ?_
  exact ⟨hy.1, hy.2.1, lt_trans hy.2.2.2 (line_zero_lt hy.1 hy.2.1)⟩

/-- Lines with a low intercept: a bound that does not depend on `n`. -/
theorem edgeInt_Iio_le (hfm : Measurable f)
    (hf : lam = volume.withDensity fun u => ENNReal.ofReal (f u)) (h0 : ∀ x, lam {x} = 0) {u : ℝ}
    (hT : 0 < T lam u) :
    edgeInt lam f n (Set.Iio u)
      ≤ ENNReal.ofReal (1 / pr ^ 2) * (2 / ENNReal.ofReal (pr * T lam u)) := by
  have hpos : 0 < pr * T lam u := mul_pos pr_pos hT
  refine le_of_tendsto' (edgeInt_tendsto lam hfm measurableSet_Iio) fun m => ?_
  refine (edgeInt_inter_le lam hfm hf h0 measurableSet_Iio m).trans (mul_le_mul_right ?_ _)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hpos).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans (mul_le_mul' ?_ ?_) (meanPos_intercept (n := n) (nu lam m) u)
  · rw [ENNReal.ofReal_mul pr_pos.le, ofReal_T]
    simp only [nu, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact le_add_right (mul_le_mul_right (measure_mono Set.Ioi_subset_Ici_self) _)
  · unfold meanPos
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => measure_mono fun y hy => ?_
    exact ⟨hy.1, hy.2.1, hy.2.2.1⟩

end Shepp.Hull
