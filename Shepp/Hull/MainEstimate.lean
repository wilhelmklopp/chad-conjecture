import Shepp.Hull.Analysis

/-!
# The main estimate for rising edges
-/

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace Shepp.Hull

variable {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Integrate out all coordinates but two. -/
theorem prob_two_coords {i j : Fin (n + 1)} (hij : i ≠ j) {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    {g : Fin (n + 1) → ℝ × ℝ → ℝ} (hg : ∀ l, Measurable (g l)) :
    (Measure.pi fun _ : Fin (n + 1) => μ)
        {y | (y i, y j) ∈ R ∧ ∀ l, l ≠ i → l ≠ j → y l ≤ g l (y i, y j)}
      = ∫⁻ z in R, ∏ l ∈ (univ.erase i).erase j, μ (Set.Iic (g l z)) ∂(μ.prod μ) := by
  classical
  set A : Set (Fin (n + 1) → ℝ) :=
    {y | (y i, y j) ∈ R ∧ ∀ l, l ≠ i → l ≠ j → y l ≤ g l (y i, y j)} with hA
  set s : Finset (Fin (n + 1)) := (univ.erase i).erase j with hs
  have mp : Measurable fun y : Fin (n + 1) → ℝ => (y i, y j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have mA : MeasurableSet A := by
    have e : A = (fun y : Fin (n + 1) → ℝ => (y i, y j)) ⁻¹' R ∩
        ⋂ l, ⋂ _ : l ≠ i, ⋂ _ : l ≠ j, {y | y l ≤ g l (y i, y j)} := by
      ext y; simp [hA]
    rw [e]
    exact (mp hR).inter (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply l) ((hg l).comp mp))
  have mf : Measurable (A.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞)) := measurable_one.indicator mA
  have his : i ∉ s := by simp [hs]
  have hjs : j ∉ s := by simp [hs]
  have hins : insert i (insert j s) = univ := by
    rw [hs, insert_erase (mem_erase.2 ⟨hij.symm, mem_univ j⟩), insert_erase (mem_univ i)]
  have hi' : i ∉ insert j s := by simp [hij, his]
  have hmem : ∀ l : s, (l : Fin (n + 1)) ≠ i ∧ (l : Fin (n + 1)) ≠ j := fun l =>
    ⟨fun e => his (e ▸ l.2), fun e => hjs (e ▸ l.2)⟩
  have inner : ∀ v w : ℝ, lmarginal (fun _ => μ) s (A.indicator 1)
      (Function.update (Function.update (0 : Fin (n + 1) → ℝ) i v) j w)
        = R.indicator (fun z => ∏ l ∈ s, μ (Set.Iic (g l z))) (v, w) := by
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
          = (Set.pi Set.univ fun l : s => Set.Iic (g l (v, w))).indicator 1 y := by
        intro y
        have h : Function.updateFinset x s y ∈ A ↔
            y ∈ Set.pi Set.univ fun l : s => Set.Iic (g l (v, w)) := by
          simp only [hA, Set.mem_ofPred_eq, ui, uj, hz, true_and, Set.mem_pi, Set.mem_univ,
            true_imp_iff, Set.mem_Iic]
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
      rw [lintegral_indicator_one (MeasurableSet.univ_pi fun l => measurableSet_Iic),
        Measure.pi_pi]
      exact prod_coe_sort s fun l => μ (Set.Iic (g l (v, w)))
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
  have mG : Measurable (R.indicator fun z => ∏ l ∈ s, μ (Set.Iic (g l z))) := by
    refine Measurable.indicator (Finset.measurable_fun_prod _ fun l _ => ?_) hR
    have hm : Monotone fun x : ℝ => μ (Set.Iic x) := fun _ _ h => measure_mono (Set.Iic_subset_Iic.2 h)
    exact hm.measurable.comp (hg l)
  calc (Measure.pi fun _ : Fin (n + 1) => μ) A
      = ∫⁻ y, A.indicator 1 y ∂(Measure.pi fun _ : Fin (n + 1) => μ) :=
        (lintegral_indicator_one mA).symm
    _ = lmarginal (fun _ => μ) univ (A.indicator 1) 0 := lintegral_eq_lmarginal_univ 0
    _ = ∫⁻ v, ∫⁻ w, R.indicator (fun z => ∏ l ∈ s, μ (Set.Iic (g l z))) (v, w) ∂μ ∂μ := by
        rw [← hins, lmarginal_insert _ mf hi']
        refine lintegral_congr fun v => ?_
        rw [lmarginal_insert _ mf hjs]
        exact lintegral_congr fun w => inner v w
    _ = ∫⁻ z, R.indicator (fun z => ∏ l ∈ s, μ (Set.Iic (g l z))) z ∂(μ.prod μ) :=
        (lintegral_prod _ mG.aemeasurable).symm
    _ = _ := lintegral_indicator hR _

/-- The summand for the step `d + 1` and the left end `i + 1`, with `z = (y i, y j)`. -/
noncomputable def G (b : ℝ) (d i : ℕ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(U μ b (z.1 - (i + 1) * ((z.2 - z.1) / (d + 1)))
    / ((z.2 - z.1) / (d + 1)))))

lemma measurable_G (b : ℝ) (d i : ℕ) : Measurable (G μ b d i) := by
  have m1 : Measurable fun z : ℝ × ℝ => (z.2 - z.1) / ((d : ℝ) + 1) :=
    (measurable_snd.sub measurable_fst).div_const _
  exact (Real.measurable_exp.comp (((measurable_U μ b).comp
    (measurable_fst.sub (m1.const_mul _))).div m1).neg).ennreal_ofReal

/-- The heights of the ends. -/
def Rg (u a : ℝ) : Set (ℝ × ℝ) := {z | u < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ a}

lemma measurableSet_Rg (u a : ℝ) : MeasurableSet (Rg u a) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

/-- One pair `(i, j)`. -/
lemma edge_term_le {u a b : ℝ} {i j : Fin (n + 1)} (hi : i ≠ 0) (hij : i < j) :
    (Measure.pi fun _ : Fin (n + 1) => μ) {y | IsEdge y i j ∧ y i < y j ∧
        (i ≠ 0 ∧ u < y i ∧ y j ≤ a ∧ b ≤ line y i j n)}
      ≤ ENNReal.ofReal (Real.exp (2 * T μ u)) *
        ∫⁻ z in Rg u a, G μ b ((j : ℕ) - i - 1) ((i : ℕ) - 1) z ∂(μ.prod μ) := by
  have hd := sub_pos.2 (cast_lt hij)
  set g : Fin (n + 1) → ℝ × ℝ → ℝ := fun l z =>
    z.1 + (z.2 - z.1) / ((j : ℝ) - (i : ℝ)) * ((l : ℝ) - (i : ℝ)) with hg
  set R : Set (ℝ × ℝ) := Rg u a ∩
    {z | b ≤ z.1 + (z.2 - z.1) / ((j : ℝ) - (i : ℝ)) * ((n : ℝ) - (i : ℝ))} with hR
  have mg : ∀ c : ℝ, Measurable fun z : ℝ × ℝ =>
      z.1 + (z.2 - z.1) / ((j : ℝ) - (i : ℝ)) * (c - (i : ℝ)) := fun c =>
    measurable_fst.add (((measurable_snd.sub measurable_fst).div_const _).mul_const _)
  have mR : MeasurableSet R :=
    (measurableSet_Rg u a).inter (measurableSet_le measurable_const (mg n))
  have hsub : {y : Fin (n + 1) → ℝ | IsEdge y i j ∧ y i < y j ∧
        (i ≠ 0 ∧ u < y i ∧ y j ≤ a ∧ b ≤ line y i j n)}
      ⊆ {y | (y i, y j) ∈ R ∧ ∀ l, l ≠ i → l ≠ j → y l ≤ g l (y i, y j)} := by
    intro y hy
    exact ⟨⟨⟨hy.2.2.2.1, hy.2.1, hy.2.2.2.2.1⟩, hy.2.2.2.2.2⟩, fun l _ _ => le_line hy.1 l⟩
  refine (measure_mono hsub).trans ?_
  rw [prob_two_coords μ hij.ne mR fun l => mg l,
    ← lintegral_const_mul _ (measurable_G μ b _ _)]
  refine le_trans (setLIntegral_mono' mR fun z hz => ?_)
    (lintegral_mono_set Set.inter_subset_left)
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hz
  have h4' : b ≤ z.1 + (z.2 - z.1) / ((j : ℝ) - (i : ℝ)) * ((n : ℝ) - (i : ℝ)) := h4
  have hs : 0 < (z.2 - z.1) / ((j : ℝ) - (i : ℝ)) := div_pos (sub_pos.2 h2) hd
  simp_rw [measure_Iic]
  rw [← ENNReal.ofReal_prod_of_nonneg fun l _ => sub_nonneg.2 (T_le_one μ _), G,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have gi : g i z = z.1 := by simp [hg]
  have gj : g j z = z.2 := by
    simp only [hg]; rw [div_mul_cancel₀ _ hd.ne']; ring
  refine (prod_le_exp (t := fun l => T μ (g l z)) (θ := T μ u) (fun l => T_le_one μ _) hij.ne
    ?_ ?_).trans ?_
  · simp only [gi]; exact T_antitone μ h1.le
  · simp only [gj]; exact T_antitone μ (h1.trans h2).le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
  have e1 : (((j : ℕ) - i - 1 : ℕ) : ℝ) + 1 = (j : ℝ) - (i : ℝ) := by
    have h : ((j : ℕ) - i - 1) + 1 + (i : ℕ) = j := by
      have : (i : ℕ) < j := hij
      omega
    have h' : (((j : ℕ) - i - 1 : ℕ) : ℝ) + 1 + ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have e2 : (((i : ℕ) - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have h : ((i : ℕ) - 1) + 1 = i := by omega
    exact_mod_cast h
  rw [e1, e2]
  set s := (z.2 - z.1) / ((j : ℝ) - (i : ℝ)) with hsdef
  have h5 := sum_tail_ge μ (n := n) (z := z.1 - i * s) (b := b) hs (by linarith)
  refine h5.trans (le_of_eq (sum_congr rfl fun l _ => ?_))
  congr 1
  simp only [hg]; ring

/-- Replace the finite sum over the pairs by the sum over all steps and left ends. -/
lemma meanPos_le_tsum {u a b : ℝ} :
    meanPos μ n (fun i j y => i ≠ 0 ∧ u < y i ∧ y j ≤ a ∧ b ≤ line y i j n)
      ≤ ENNReal.ofReal (Real.exp (2 * T μ u)) *
        ∑' d : ℕ, ∑' i : ℕ, ∫⁻ z in Rg u a, G μ b d i z ∂(μ.prod μ) := by
  classical
  set F : ℕ × ℕ → ℝ≥0∞ := fun p => ∫⁻ z in Rg u a, G μ b p.1 p.2 z ∂(μ.prod μ) with hF
  set S : Finset (Fin (n + 1) × Fin (n + 1)) := univ.filter fun p => p.1 ≠ 0 ∧ p.1 < p.2 with hS
  set φ : Fin (n + 1) × Fin (n + 1) → ℕ × ℕ :=
    fun p => ((p.2 : ℕ) - p.1 - 1, (p.1 : ℕ) - 1) with hφ
  have hinj : Set.InjOn φ S := by
    intro p hp q hq e
    have hp' := (mem_filter.1 (mem_coe.1 hp)).2
    have hq' := (mem_filter.1 (mem_coe.1 hq)).2
    have p0 : (p.1 : ℕ) ≠ 0 := fun h => hp'.1 (Fin.ext h)
    have q0 : (q.1 : ℕ) ≠ 0 := fun h => hq'.1 (Fin.ext h)
    have p1 : (p.1 : ℕ) < p.2 := hp'.2
    have q1 : (q.1 : ℕ) < q.2 := hq'.2
    have e1 : (p.2 : ℕ) - p.1 - 1 = (q.2 : ℕ) - q.1 - 1 := congrArg Prod.fst e
    have e2 : (p.1 : ℕ) - 1 = (q.1 : ℕ) - 1 := congrArg Prod.snd e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have h1 : meanPos μ n (fun i j y => i ≠ 0 ∧ u < y i ∧ y j ≤ a ∧ b ≤ line y i j n)
      ≤ ∑ p ∈ S, ENNReal.ofReal (Real.exp (2 * T μ u)) * F (φ p) := by
    unfold meanPos
    rw [← Fintype.sum_prod_type', hS, sum_filter]
    refine sum_le_sum fun p _ => ?_
    split_ifs with h
    · exact edge_term_le μ h.1 h.2
    · refine (measure_mono_null (t := ∅) (fun y hy => ?_) measure_empty).le
      exact h ⟨hy.2.2.1, hy.1.1⟩
  refine h1.trans ?_
  rw [← mul_sum, ← sum_image (f := F) hinj]
  gcongr
  exact (sum_le_tsum _).trans (tsum_prod (f := fun d i => F (d, i))).le

/-- The sum over the left ends and the steps for fixed heights of the ends. -/
lemma tsum_G_le {u a b : ℝ} (hab : a < b) (hT : ∀ w, 0 < T μ w) {z : ℝ × ℝ} (hz : z ∈ Rg u a) :
    ∑' d : ℕ, ∑' i : ℕ, G μ b d i z
      ≤ ∫⁻ w in Set.Iio z.1, ENNReal.ofReal ((z.2 - z.1) / U μ b w ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hδ : 0 < z.2 - z.1 := sub_pos.2 h2
  set δ := z.2 - z.1 with hδdef
  have hUp : ∀ w ∈ Set.Iio z.1, 0 < U μ b w := fun w hw =>
    U_pos μ hT (lt_trans hw (h2.trans (h3.trans_lt hab)))
  have step : ∀ d : ℕ, ∑' i : ℕ, G μ b d i z ≤ ∫⁻ w in Set.Iio z.1,
      ENNReal.ofReal (1 / δ) *
        ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * Real.exp (-(((d + 1 : ℕ) : ℝ) * (U μ b w / δ)))) := by
    intro d
    have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hs : 0 < δ / ((d : ℝ) + 1) := div_pos hδ hd
    have hmono : MonotoneOn (fun w => ENNReal.ofReal (Real.exp (-(U μ b w / (δ / ((d : ℝ) + 1))))))
        (Set.Iio z.1) := by
      intro w _ w' _ h
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
      exact div_le_div_of_nonneg_right (U_antitone μ b h) hs.le
    refine (sum_grid_le hmono hs).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_of_eq (lintegral_congr fun w => ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    rw [show U μ b w / (δ / ((d : ℝ) + 1)) = ((d : ℝ) + 1) * (U μ b w / δ) by field_simp]
    field_simp
  refine (tsum_le_tsum step).trans ?_
  have mm : ∀ d : ℕ, Measurable fun w => ENNReal.ofReal (1 / δ) *
      ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * Real.exp (-(((d + 1 : ℕ) : ℝ) * (U μ b w / δ)))) := by
    intro d
    exact ((Real.measurable_exp.comp ((((measurable_U μ b).div_const δ).const_mul _).neg)).const_mul
      _).ennreal_ofReal.const_mul _
  rw [← lintegral_tsum fun d => (mm d).aemeasurable]
  refine setLIntegral_mono' measurableSet_Iio fun w hw => ?_
  have hx : 0 < U μ b w / δ := div_pos (hUp w hw) hδ
  rw [ENNReal.tsum_mul_left]
  have h5 : ∑' d : ℕ, ENNReal.ofReal
      (((d + 1 : ℕ) : ℝ) * Real.exp (-(((d + 1 : ℕ) : ℝ) * (U μ b w / δ))))
        ≤ ENNReal.ofReal (1 / (U μ b w / δ) ^ 2) :=
    (tsum_comp_le_tsum_of_injective (Nat.succ_injective)
      fun d : ℕ => ENNReal.ofReal ((d : ℝ) * Real.exp (-((d : ℝ) * (U μ b w / δ))))).trans
        (tsum_mul_exp_le hx)
  calc _ ≤ ENNReal.ofReal (1 / δ) * ENNReal.ofReal (1 / (U μ b w / δ) ^ 2) := by gcongr
    _ = ENNReal.ofReal (δ / U μ b w ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have := (hUp w hw).ne'
        field_simp

/-- The rising edges that start above `u`, end below `a`, and whose line gets above `b`. -/
theorem meanPos_main {u a b : ℝ} (hua : u < a) (hab : a < b) (hT : ∀ w, 0 < T μ w) :
    meanPos μ n (fun i j y => i ≠ 0 ∧ u < y i ∧ y j ≤ a ∧ b ≤ line y i j n)
      ≤ ENNReal.ofReal (Real.exp (2 * T μ u) * (1 + Real.log (V μ b u / V μ b a) / 4)) := by
  have hub := hua.trans hab
  have hlog : 0 ≤ Real.log (V μ b u / V μ b a) :=
    Real.log_nonneg ((one_le_div (V_pos μ hT hab)).2 (V_antitone μ b hua.le))
  refine (meanPos_le_tsum μ).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  -- one integral over the heights and the intercept
  set E : ℝ → ℝ≥0∞ := fun w => ∫⁻ p in {p : ℝ × ℝ | w < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ a},
    ENNReal.ofReal (p.2 - p.1) ∂(μ.prod μ) with hE
  have s1 : ∑' d : ℕ, ∑' i : ℕ, ∫⁻ z in Rg u a, G μ b d i z ∂(μ.prod μ)
      = ∫⁻ z in Rg u a, ∑' d : ℕ, ∑' i : ℕ, G μ b d i z ∂(μ.prod μ) := by
    rw [lintegral_tsum fun d => (Measurable.tsum fun i => measurable_G μ b d i).aemeasurable]
    refine tsum_congr fun d => ?_
    rw [lintegral_tsum fun i => (measurable_G μ b d i).aemeasurable]
  rw [s1]
  refine (setLIntegral_mono' (measurableSet_Rg u a) fun z hz => tsum_G_le μ hab hT hz).trans ?_
  -- exchange
  set H : (ℝ × ℝ) → ℝ → ℝ≥0∞ := fun z w =>
    ({q : (ℝ × ℝ) × ℝ | q.1 ∈ Rg u a ∧ q.2 < q.1.1}.indicator
      fun q => ENNReal.ofReal ((q.1.2 - q.1.1) / U μ b q.2 ^ 2)) (z, w) with hH
  have mQ : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1 ∈ Rg u a ∧ q.2 < q.1.1} :=
    (measurable_fst (measurableSet_Rg u a)).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
  have mH : Measurable (Function.uncurry H) := by
    have : Measurable fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal ((q.1.2 - q.1.1) / U μ b q.2 ^ 2) :=
      (((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst)).div
        (((measurable_U μ b).comp measurable_snd).pow_const 2)).ennreal_ofReal
    exact this.indicator mQ
  have s2 : ∫⁻ z in Rg u a, ∫⁻ w in Set.Iio z.1, ENNReal.ofReal ((z.2 - z.1) / U μ b w ^ 2) ∂volume
      ∂(μ.prod μ) = ∫⁻ z, ∫⁻ w, H z w ∂volume ∂(μ.prod μ) := by
    rw [← lintegral_indicator (measurableSet_Rg u a)]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ Rg u a
    · rw [Set.indicator_of_mem hz, ← lintegral_indicator measurableSet_Iio]
      refine lintegral_congr fun w => ?_
      by_cases hw : w < z.1
      · have e : H z w = ENNReal.ofReal ((z.2 - z.1) / U μ b w ^ 2) :=
          Set.indicator_of_mem (show (z, w) ∈ {q : (ℝ × ℝ) × ℝ |
            q.1 ∈ Rg u a ∧ q.2 < q.1.1} from ⟨hz, hw⟩) _
        rw [Set.indicator_of_mem (Set.mem_Iio.2 hw), e]
      · have e : H z w = 0 := Set.indicator_of_notMem (fun h : (z, w) ∈ {q : (ℝ × ℝ) × ℝ |
          q.1 ∈ Rg u a ∧ q.2 < q.1.1} => hw h.2) _
        have hw' : w ∉ Set.Iio z.1 := fun h => hw (Set.mem_Iio.1 h)
        rw [Set.indicator_of_notMem hw', e]
    · rw [Set.indicator_of_notMem hz]
      have : ∀ w, H z w = 0 := fun w => Set.indicator_of_notMem
        (fun h : (z, w) ∈ {q : (ℝ × ℝ) × ℝ | q.1 ∈ Rg u a ∧ q.2 < q.1.1} => hz h.1) _
      simp_rw [this, lintegral_zero]
  rw [s2, lintegral_lintegral_swap mH.aemeasurable]
  -- the integral over the heights for a given intercept
  have hHle : ∀ w, ∫⁻ z, H z w ∂(μ.prod μ)
      ≤ (Set.Iio a).indicator (fun w => ENNReal.ofReal (1 / U μ b w ^ 2) * E (max w u)) w := by
    intro w
    by_cases hw : w < a
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 hw)]
      have mS : MeasurableSet {p : ℝ × ℝ | max w u < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ a} :=
        measurableSet_Rg (max w u) a
      simp only [hE]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator mS]
      refine lintegral_mono fun z => ?_
      change H z w ≤ _
      by_cases hz : (z, w) ∈ {q : (ℝ × ℝ) × ℝ | q.1 ∈ Rg u a ∧ q.2 < q.1.1}
      · have hz' : z ∈ {p : ℝ × ℝ | max w u < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ a} :=
          ⟨max_lt hz.2 hz.1.1, hz.1.2.1, hz.1.2.2⟩
        have e : H z w = ENNReal.ofReal ((z.2 - z.1) / U μ b w ^ 2) := Set.indicator_of_mem hz _
        rw [e, Set.indicator_of_mem hz', ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        ring
      · have e : H z w = 0 := Set.indicator_of_notMem hz _
        rw [e]
        exact zero_le
    · have : ∀ z, H z w = 0 := fun z => Set.indicator_of_notMem
        (fun h : (z, w) ∈ {q : (ℝ × ℝ) × ℝ | q.1 ∈ Rg u a ∧ q.2 < q.1.1} =>
          hw (h.2.trans (h.1.2.1.trans_le h.1.2.2))) _
      simp_rw [this, lintegral_zero]
      exact zero_le
  refine (lintegral_mono hHle).trans ?_
  rw [lintegral_indicator measurableSet_Iio]
  have hsplit : Set.Iio a ⊆ Set.Iic u ∪ Set.Ioc u a := by
    intro w hw
    rcases le_or_gt w u with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_of_lt hw⟩
  refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  refine add_le_add ?_ ?_
  · refine (setLIntegral_mono' measurableSet_Iic fun w hw => ?_).trans (lintegral_left μ hub hT)
    have hw' : w ≤ u := hw
    rw [max_eq_right hw']
    have h1 : E u ≤ ENNReal.ofReal (T μ u * U μ b u) := by
      refine (mean_diff_le μ hab.le hub).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [V_nonneg μ hub.le]
    calc _ ≤ ENNReal.ofReal (1 / U μ b w ^ 2) * ENNReal.ofReal (T μ u * U μ b u) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · refine (setLIntegral_mono' measurableSet_Ioc fun w hw => ?_).trans
      (lintegral_log_bound μ hua.le hab hT)
    rw [max_eq_left hw.1.le]
    have h1 : E w ≤ ENNReal.ofReal (T μ w * U μ b w - V μ b w) :=
      mean_diff_le μ hab.le (hw.2.trans_lt hab)
    calc _ ≤ ENNReal.ofReal (1 / U μ b w ^ 2) * ENNReal.ofReal (T μ w * U μ b w - V μ b w) := by
          gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end Shepp.Hull
