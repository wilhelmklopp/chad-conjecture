import Shepp.Exponents.Main

/-!
# Random exponents: the bound is the supremum

For the magnitudes `exp (-L ^ (2 k))`, `k = 0, …, m`, and large `L` the term of rank `k` dominates at
`x = exp (L ^ (2 k + 1))` if its exponent is larger than those of all ranks before it. Each change of sign
between neighbours among these records gives a zero in `(1, ∞)`, and by the reflection `t j ↦ 1 - t j` there
are on average as many in `(0, 1)`. So the mean number of zeros comes arbitrarily close to `1/2 + … + 1/N`,
and the bound of `expectedRoots_le_harmonic` is the supremum over all magnitudes (`iSup_expectedRoots`).
-/

open MeasureTheory Finset Filter

namespace Shepp

namespace Sharp

open ContinuousModel (sn)

variable {m N : ℕ}

/-- The rapidly decreasing magnitudes `exp (-L ^ (2 k))`. -/
noncomputable def mags (m : ℕ) (L : ℝ) (k : Fin (m + 1)) : ℝ := Real.exp (-L ^ (2 * (k : ℕ)))

/-- A term that is much larger than all others determines the sign of the sum. -/
theorem sign_dom {v : Fin N → ℝ} {j : Fin N} (hj : v j ≠ 0)
    (h : ∀ l, l ≠ j → |v l| ≤ Real.exp (-(N : ℝ)) * |v j|) : 0 < v j * ∑ l, v l := by
  have hpos : 0 < |v j| := abs_pos.2 hj
  have hsum : ∑ l, v l = v j + ∑ l ∈ univ.erase j, v l := (add_sum_erase univ v (mem_univ j)).symm
  set R := ∑ l ∈ univ.erase j, v l with hR
  have h1 : |R| ≤ N * (Real.exp (-(N : ℝ)) * |v j|) := by
    calc |R| ≤ ∑ l ∈ univ.erase j, |v l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ univ.erase j, Real.exp (-(N : ℝ)) * |v j| :=
          sum_le_sum fun l hl => h l (ne_of_mem_erase hl)
      _ ≤ ∑ _l : Fin N, Real.exp (-(N : ℝ)) * |v j| :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (N : ℝ) * Real.exp (-(N : ℝ)) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have := Real.add_one_le_exp (N : ℝ)
    linarith
  have h3 : |R| < |v j| := by
    calc |R| ≤ (N * Real.exp (-(N : ℝ))) * |v j| := by rw [mul_assoc]; exact h1
      _ < 1 * |v j| := mul_lt_mul_of_pos_right h2 hpos
      _ = |v j| := one_mul _
  have h4 : |v j * R| < |v j| * |v j| := by
    rw [abs_mul]; exact mul_lt_mul_of_pos_left h3 hpos
  rw [hsum, mul_add]
  have h5 := neg_abs_le (v j * R)
  rw [abs_mul_abs_self] at h4
  linarith

/-- Heights: rank `j`, a record, against an earlier rank `l`, whose exponent is smaller by `d ≥ δ`. -/
theorem gap_before {δ L P E d M : ℝ} (hM : 0 ≤ M) (hP : 1 ≤ P) (hE : 0 ≤ E) (hd : δ ≤ d) (hL : 0 ≤ L)
    (hδL : M + 1 ≤ δ * L) : M + P ≤ E + P * L * d := by
  have h1 : P * L * δ ≤ P * L * d := mul_le_mul_of_nonneg_left hd (by positivity)
  have h2 : P * (M + 1) ≤ P * (δ * L) := mul_le_mul_of_nonneg_left hδL (by linarith)
  have h3 : 1 * M ≤ P * M := mul_le_mul_of_nonneg_right hP hM
  nlinarith

/-- Heights: rank `j` against a later rank, for exponents that differ by at most `1`. -/
theorem gap_after {L P E d M : ℝ} (hM : 0 ≤ M) (hP : 1 ≤ P) (hE : P * L * L ≤ E) (hd : d ≤ 1)
    (hL : M + 2 ≤ L) : M + P + P * L * d ≤ E := by
  have h1 : P * L * d ≤ P * L * 1 := mul_le_mul_of_nonneg_left hd (by nlinarith)
  have h2 : M + 1 ≤ L * L - L := by nlinarith
  have h3 : P * (M + 1) ≤ P * (L * L - L) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 1 * M ≤ P * M := mul_le_mul_of_nonneg_right hP hM
  nlinarith

/-- At `exp (L ^ (2 j + 1))` the function has the sign of term `j` if `j` is a record. -/
theorem sign_at {δ L : ℝ} (hL1 : (m : ℝ) + 3 ≤ L) (hL2 : (m : ℝ) + 2 ≤ δ * L)
    {w : Fin (m + 1) → ℝ} (hw : w ∈ good m 0 δ) {j : Fin (m + 1)} (hj : j ∈ pre 1 w) :
    0 < w j * expSum (mags m L) w (Real.exp (L ^ (2 * (j : ℕ) + 1))) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hL0 : 1 ≤ L := by linarith
  simp only [pre, mem_filter, mem_univ, true_and] at hj
  set Y : ℝ := L ^ (2 * (j : ℕ) + 1) with hY
  set v : Fin (m + 1) → ℝ := fun l => mags m L l * sn (w l) * Real.exp Y ^ (1 - |w l|) with hv
  have habs : ∀ l, |v l| = Real.exp (-L ^ (2 * (l : ℕ)) + Y * (1 - |w l|)) := by
    intro l
    rw [hv]
    simp only [mags]
    rw [abs_mul, abs_mul, ContinuousModel.abs_sn, mul_one, abs_of_pos (Real.exp_pos _), ← Real.exp_mul,
      abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  have hP : (1 : ℝ) ≤ L ^ (2 * (j : ℕ)) := one_le_pow₀ hL0
  have hYP : Y = L ^ (2 * (j : ℕ)) * L := pow_succ _ _
  have hdom : 0 < v j * ∑ l, v l := by
    refine sign_dom (abs_pos.1 (by rw [habs]; exact Real.exp_pos _)) fun l hl => ?_
    rw [habs, habs, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    rcases lt_or_gt_of_ne hl with h | h
    · have h1 := hj.2 l h
      have h2 := hw.2.1 l j hl
      rw [abs_of_pos (by linarith)] at h2
      have := gap_before (L := L) (E := L ^ (2 * (l : ℕ))) (by linarith : (0 : ℝ) ≤ m + 1) hP
        (by positivity) h2 (by linarith) (by linarith)
      rw [hYP]
      linarith
    · have h1 : L ^ (2 * (j : ℕ)) * L * L ≤ L ^ (2 * (l : ℕ)) := by
        rw [← pow_succ, ← pow_succ]
        exact pow_le_pow_right₀ hL0 (by have : (j : ℕ) < l := h; omega)
      have h2 : |w j| - |w l| ≤ 1 := by linarith [hj.1, abs_nonneg (w l)]
      have := gap_after (by linarith : (0 : ℝ) ≤ m + 1) hP h1 h2 (by linarith)
      rw [hYP]
      linarith
  have hc : 0 < mags m L j * Real.exp Y ^ (1 - |w j|) :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have h1 : v j * ∑ l, v l
      = mags m L j * Real.exp Y ^ (1 - |w j|) * (sn (w j) * ∑ l, v l) := by
    rw [hv]; ring
  rw [h1] at hdom
  have h2 : 0 < sn (w j) * ∑ l, v l := (mul_pos_iff_of_pos_left hc).1 hdom
  have h3 : w j = |w j| * sn (w j) := by
    rcases le_or_gt 0 (w j) with h | h
    · rw [ContinuousModel.sn_of_nonneg h, abs_of_nonneg h, mul_one]
    · rw [ContinuousModel.sn_of_neg h, abs_of_neg h]; ring
  have h4 : w j * expSum (mags m L) w (Real.exp Y) = |w j| * (sn (w j) * ∑ l, v l) := by
    rw [← mul_assoc, ← h3]; rfl
  rw [h4]
  exact mul_pos (hw.1 j) h2

/-- The changes of sign along the records give zeros in `(1, ∞)`. -/
theorem signChanges_le_encard {δ L : ℝ} (hL1 : (m : ℝ) + 3 ≤ L) (hL2 : (m : ℝ) + 2 ≤ δ * L)
    {w : Fin (m + 1) → ℝ} (hw : w ∈ good m 0 δ) :
    ((signChanges (pre 1 w) w : ℕ) : ℕ∞) ≤ {x ∈ Set.Ioi (1 : ℝ) | expSum (mags m L) w x = 0}.encard := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases Set.finite_or_infinite {x ∈ Set.Ioi (1 : ℝ) | expSum (mags m L) w x = 0} with hZ | hZ
  swap
  · rw [hZ.encard_eq]; exact le_top
  rw [← hZ.cast_ncard_eq]
  refine Nat.cast_le.2 (signChanges_le_ncard_zeros (expSum (mags m L) w) ?_ (pre 1 w) w
    (fun j => Real.exp (L ^ (2 * (j : ℕ) + 1))) ?_ (fun j hj => sign_at hL1 hL2 hw hj) _ hZ ?_)
  · unfold expSum
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      (Real.continuous_rpow_const (by linarith [hw.2.2 j]))
  · intro i _ j _ hij
    refine Real.exp_lt_exp.2 (pow_lt_pow_right₀ (by linarith) ?_)
    have : (i : ℕ) < j := hij
    omega
  · intro i _ j _ x h1 _ h3
    have : 0 < L ^ (2 * (i : ℕ) + 1) := pow_pos (by linarith) _
    exact ⟨(Real.one_lt_exp_iff.2 this).trans h1, h3⟩

theorem mem_pre_iff (j : Fin (m + 1)) (u : Fin (m + 1) → ℝ) : j ∈ pre 1 u ↔ u ∈ recSet 1 (Iic j) j := by
  simp only [pre, recSet, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_Iic]
  exact and_congr_right fun _ => ⟨fun h l hl hne => h l (lt_of_le_of_ne hl hne),
    fun h l hl => h l hl.le hl.ne⟩

theorem measurableSet_pre (j : Fin (m + 1)) : MeasurableSet {u : Fin (m + 1) → ℝ | j ∈ pre 1 u} := by
  have e : {u : Fin (m + 1) → ℝ | j ∈ pre 1 u} = recSet 1 (Iic j) j := Set.ext fun u => mem_pre_iff j u
  rw [e]; exact measurableSet_recSet 1 _ j

theorem integrable_changes (G : Set (Fin (m + 1) → ℝ)) :
    Integrable (fun u => (signChanges (pre 1 u) u : ℝ)) ((cube (m + 1)).restrict G) :=
  integrable_signChanges unif G (fun x => x) measurable_id (pre 1) measurableSet_pre (fun _ => 1)
    (fun u => u) fun _ _ => (one_mul _).symm

/-- The mean number of changes of sign along the records. -/
theorem le_integral_changes {δ : ℝ} (hδ : 0 < δ) :
    (1 - 2 * ((m : ℝ) + 1) ^ 2 * δ) * ∑ s ∈ range (m + 1), 1 / ((s : ℝ) + 1) - 1
      ≤ 2 * ∫ u in good m 0 δ, (signChanges (pre 1 u) u : ℝ) ∂cube (m + 1) := by
  have hε : (cube (m + 1)).real (good m 0 δ)ᶜ ≤ 2 * ((m : ℝ) + 1) ^ 2 * δ := by
    have := prob_good_compl (n := m) (le_refl (0 : ℝ)) zero_le_one hδ
    rwa [mul_zero, zero_add] at this
  have hinj : ∀ u ∈ good m 0 δ, ∀ i l, i ≠ l → |u i| ≠ |u l| := fun u hu i l hil h => by
    have := hu.2.1 i l hil
    rw [h, sub_self, abs_zero] at this
    linarith
  have hSf : ∀ (j : Fin (m + 1)) (u : Fin (m + 1) → ℝ), pre 1 (Function.update u j (-u j)) = pre 1 u := by
    intro j u
    ext i
    rw [mem_pre_iff, mem_pre_iff, flip_mem_recSet]
  have hA := two_mul_integral_signChanges unif (good m 0 δ) (fun x => x) measurable_id (fun _ => rfl)
    (measurableSet_good 0 δ) (good_flip 0 δ) (fun u hu l => abs_pos.1 (hu.1 l)) (pre 1) measurableSet_pre
    hSf (fun _ => 1) (fun _ => one_ne_zero) (fun u => u) (fun _ _ => (one_mul _).symm)
  have hC := le_integral_card unif (good m 0 δ) one_pos le_rfl (unif_real_abs_le zero_le_one le_rfl)
    (measurableSet_good 0 δ) (good_perm 0 δ) hinj hε (pre 1) (fun j => Iic j) (fun j => by simp)
    mem_pre_iff (Equiv.refl _) (fun j => by rw [Fin.card_Iic]; rfl)
  rw [Real.log_one, add_zero] at hC
  have hSint := integrable_card ((cube (m + 1)).restrict (good m 0 δ)) (pre 1) measurableSet_pre
  have hNint := integrable_card ((cube (m + 1)).restrict (good m 0 δ)) (fun u => nbrs (pre 1 u))
    (measurableSet_mem_nbrs (pre 1) measurableSet_pre)
  have hmono : ∫ u in good m 0 δ, (#(pre 1 u) : ℝ) ∂cube (m + 1)
      ≤ ∫ u in good m 0 δ, ((#(nbrs (pre 1 u)) : ℝ) + 1) ∂cube (m + 1) :=
    integral_mono hSint (hNint.add (integrable_const 1))
      (fun u => by exact_mod_cast card_le_card_nbrs_add_one (pre 1 u))
  rw [integral_add hNint (integrable_const 1), setIntegral_const, smul_eq_mul, mul_one] at hmono
  have hG1 : (cube (m + 1)).real (good m 0 δ) ≤ 1 := measureReal_le_one
  linarith

/-- The zeros in `(0, 1)` are the inverses of the zeros in `(1, ∞)` for the reflected exponents. -/
theorem encard_refl_le (b : Fin N → ℝ) {w : Fin N → ℝ} (hw : ∀ j, -1 < w j ∧ w j ≤ 1) :
    {x ∈ Set.Ioi (1 : ℝ) | expSum b (refl w) x = 0}.encard
      ≤ {x ∈ Set.Ioo (0 : ℝ) 1 | expSum b w x = 0}.encard := by
  refine Set.encard_le_encard_of_injOn (f := fun x => x⁻¹) ?_ inv_injective.injOn
  rintro x ⟨hx, h0⟩
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := by linarith
  have h1 := expSum_refl b hw (inv_pos.2 hx0)
  rw [inv_inv, h0] at h1
  exact ⟨⟨inv_pos.2 hx0, inv_lt_one_of_one_lt₀ hx1⟩, (mul_eq_zero.1 h1.symm).resolve_left hx0.ne'⟩

/-- All positive zeros: changes of sign along the records, for the exponents and for the reflected ones. -/
theorem changes_add_le {δ L : ℝ} (hL1 : (m : ℝ) + 3 ≤ L) (hL2 : (m : ℝ) + 2 ≤ δ * L)
    {w : Fin (m + 1) → ℝ} (hw : ∀ j, |w j| ≤ 1) :
    (good m 0 δ).indicator (fun u => ENNReal.ofReal (signChanges (pre 1 u) u : ℝ)) w
      + (good m 0 δ).indicator (fun u => ENNReal.ofReal (signChanges (pre 1 u) u : ℝ)) (refl w)
      ≤ ({x ∈ Set.Ioi (0 : ℝ) | expSum (mags m L) w x = 0}.encard : ENNReal) := by
  set A := {x ∈ Set.Ioi (1 : ℝ) | expSum (mags m L) w x = 0} with hA
  set B := {x ∈ Set.Ioo (0 : ℝ) 1 | expSum (mags m L) w x = 0} with hB
  have h1 : (good m 0 δ).indicator (fun u => ENNReal.ofReal (signChanges (pre 1 u) u : ℝ)) w
      ≤ (A.encard : ENNReal) := by
    by_cases h : w ∈ good m 0 δ
    · rw [Set.indicator_of_mem h, ENNReal.ofReal_natCast, ← ENat.toENNReal_coe]
      exact ENat.toENNReal_mono (signChanges_le_encard hL1 hL2 h)
    · rw [Set.indicator_of_notMem h]; exact zero_le
  have h2 : (good m 0 δ).indicator (fun u => ENNReal.ofReal (signChanges (pre 1 u) u : ℝ)) (refl w)
      ≤ (B.encard : ENNReal) := by
    by_cases h : refl w ∈ good m 0 δ
    · rw [Set.indicator_of_mem h, ENNReal.ofReal_natCast, ← ENat.toENNReal_coe]
      refine ENat.toENNReal_mono ((signChanges_le_encard hL1 hL2 h).trans (encard_refl_le _ fun j => ?_))
      have h3 := h.1 j
      rw [abs_refl hw] at h3
      have h4 := abs_lt.1 (by linarith : |w j| < 1)
      exact ⟨h4.1, h4.2.le⟩
    · rw [Set.indicator_of_notMem h]; exact zero_le
  have hd : Disjoint A B := Set.disjoint_left.2 fun x hx hx' => lt_asymm (a := x) (b := 1) hx'.1.2 hx.1
  refine (add_le_add h1 h2).trans ?_
  rw [← ENat.toENNReal_add, ← Set.encard_union_eq hd]
  refine ENat.toENNReal_mono (Set.encard_le_encard ?_)
  rintro x (hx | hx)
  · exact ⟨lt_trans (one_pos : (0 : ℝ) < 1) hx.1, hx.2⟩
  · exact ⟨hx.1.1, hx.2⟩

/-- The lower bound for the magnitudes `mags m L`, `L` large. -/
theorem expectedRoots_mags_ge {δ L : ℝ} (hδ : 0 < δ) (hL1 : (m : ℝ) + 3 ≤ L) (hL2 : (m : ℝ) + 2 ≤ δ * L) :
    ENNReal.ofReal ((1 - 2 * ((m : ℝ) + 1) ^ 2 * δ) * ∑ s ∈ range (m + 1), 1 / ((s : ℝ) + 1) - 1)
      ≤ expectedRoots (mags m L) := by
  have hG := measurableSet_good (n := m) 0 δ
  have hint := integrable_changes (good m 0 δ)
  set g : (Fin (m + 1) → ℝ) → ENNReal :=
    (good m 0 δ).indicator fun u => ENNReal.ofReal (signChanges (pre 1 u) u : ℝ) with hg
  have hgm : AEMeasurable g (cube (m + 1)) :=
    (aemeasurable_indicator_iff hG).2 hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hI0 : 0 ≤ ∫ u in good m 0 δ, (signChanges (pre 1 u) u : ℝ) ∂cube (m + 1) :=
    integral_nonneg fun _ => Nat.cast_nonneg _
  have h1 : ∫⁻ w, g w ∂cube (m + 1)
      = ENNReal.ofReal (∫ u in good m 0 δ, (signChanges (pre 1 u) u : ℝ) ∂cube (m + 1)) := by
    rw [hg, lintegral_indicator hG,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => Nat.cast_nonneg _)]
  have hr := measurePreserving_refl (m + 1)
  have h2 : ∫⁻ w, g (refl w) ∂cube (m + 1) = ∫⁻ w, g w ∂cube (m + 1) := by
    have := lintegral_map' (μ := cube (m + 1)) (f := g) (g := refl) (by rwa [hr.map_eq])
      hr.measurable.aemeasurable
    rw [hr.map_eq] at this
    exact this.symm
  calc _ ≤ ENNReal.ofReal (2 * ∫ u in good m 0 δ, (signChanges (pre 1 u) u : ℝ) ∂cube (m + 1)) :=
        ENNReal.ofReal_le_ofReal (le_integral_changes hδ)
    _ = ∫⁻ w, g w ∂cube (m + 1) + ∫⁻ w, g (refl w) ∂cube (m + 1) := by
        rw [h2, h1, two_mul, ENNReal.ofReal_add hI0 hI0]
    _ = ∫⁻ w, (g w + g (refl w)) ∂cube (m + 1) := (lintegral_add_left' hgm _).symm
    _ ≤ ∫⁻ w, ({x ∈ Set.Ioi (0 : ℝ) | expSum (mags m L) w x = 0}.encard : ENNReal) ∂cube (m + 1) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ContinuousModel.ae_mem_cube (m + 1)] with w hw
        exact changes_add_le hL1 hL2 fun j => abs_le.2 ⟨(hw j).1, (hw j).2.le⟩
    _ = expectedRoots (mags m L) := (expectedRoots_eq _).symm

end Sharp

open Sharp in
/-- **The bound for random exponents is exact.** For `N = m + 1` terms the supremum over all positive
magnitudes `a` of the mean number of positive zeros of `∑ ε j * a j * x ^ t j` is `1/2 + 1/3 + … + 1/N`. -/
theorem iSup_expectedRoots (m : ℕ) :
    ⨆ (a : Fin (m + 1) → ℝ) (_ : ∀ j, 0 < a j), expectedRoots a
      = ENNReal.ofReal (∑ s ∈ range m, 1 / ((s : ℝ) + 2)) := by
  refine le_antisymm (iSup₂_le fun a ha => expectedRoots_le_harmonic a ha) ?_
  set S := ∑ s ∈ range (m + 1), 1 / ((s : ℝ) + 1) with hS
  have hSe : S - 1 = ∑ s ∈ range m, 1 / ((s : ℝ) + 2) := by
    rw [hS, sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, div_one, add_sub_cancel_right]
    exact sum_congr rfl fun s _ => by rw [add_assoc]; norm_num
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal ((1 - 2 * ((m : ℝ) + 1) ^ 2 * δ) * S - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (∑ s ∈ range m, 1 / ((s : ℝ) + 2)))) := by
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have hc : Continuous fun δ : ℝ => (1 - 2 * ((m : ℝ) + 1) ^ 2 * δ) * S - 1 := by fun_prop
    have := hc.tendsto 0
    rwa [mul_zero, sub_zero, one_mul, hSe] at this
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  refine (expectedRoots_mags_ge (L := max ((m : ℝ) + 3) (((m : ℝ) + 2) / δ)) hδ' (le_max_left _ _) ?_).trans
    (le_iSup₂_of_le (mags m _) (fun j => Real.exp_pos _) le_rfl)
  rw [← div_le_iff₀' hδ']
  exact le_max_right _ _

end Shepp
