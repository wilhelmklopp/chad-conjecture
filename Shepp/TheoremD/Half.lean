import Shepp.TheoremD.Law

/-!
# The factor `1/2` from the other terms

`half2`: with the `j`-th term as unit, the `i`-th term at a zero has the size `|1 + R|`, where `R` is a
symmetric sum. The mean of `f (u0 + log |1 + R|)` over `|1 + R| ≤ 1` is about `f u0 / 2`.
-/

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace Shepp.Hull

variable {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {β : ℝ}

/-- Integrate one coordinate first. -/
theorem lintegral_update {G : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G) (i : Fin (n + 1)) :
    ∫⁻ a, G a ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫⁻ a, ∫⁻ t, G (Function.update a i t) ∂μ ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  set g : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun a => ∫⁻ t, G (Function.update a i t) ∂μ with hg
  have mg : Measurable g := by
    have : g = lmarginal (fun _ => μ) {i} G := (lmarginal_singleton (μ := fun _ => μ) G i).symm
    rw [this]
    exact hG.lmarginal _
  rw [lintegral_eq_lmarginal_univ (μ := fun _ : Fin (n + 1) => μ) (0 : Fin (n + 1) → ℝ),
    lintegral_eq_lmarginal_univ (μ := fun _ : Fin (n + 1) => μ) (f := g) (0 : Fin (n + 1) → ℝ),
    lmarginal_erase' _ hG (mem_univ i), lmarginal_erase' _ mg (mem_univ i)]
  congr 2
  funext x
  simp only [hg, Function.update_idem]
  simp

/-- The mean of `|x| ^ (-2β)` on `[-1, 1]`. -/
lemma lintegral_rpow_Ioc (hβ' : β < 1 / 2) :
    ∫⁻ b in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (b ^ (-(2 * β))) = ENNReal.ofReal (1 / (1 - 2 * β)) := by
  have hr : -1 < -(2 * β) := by linarith
  have hi : IntervalIntegrable (fun b : ℝ => b ^ (-(2 * β))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun b hb => Real.rpow_nonneg hb.1.le _)),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hr), Real.one_rpow,
    Real.zero_rpow (by linarith)]
  congr 1
  ring_nf

/-- `|x| ^ (-2β)` on `[-1, 1]`. -/
noncomputable def pw (β x : ℝ) : ℝ≥0∞ :=
  (Set.Icc (-1 : ℝ) 1).indicator (fun x => ENNReal.ofReal (|x| ^ (-(2 * β)))) x

lemma measurable_pw : Measurable (pw β) :=
  (continuous_abs.measurable.pow_const _).ennreal_ofReal.indicator measurableSet_Icc

lemma pw_neg (x : ℝ) : pw β (-x) = pw β x := by
  unfold pw
  by_cases h : x ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (by constructor <;> linarith [h.1, h.2]), abs_neg]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (by
      constructor <;> linarith [h'.1, h'.2])]

lemma lintegral_pw_Ioi (hβ' : β < 1 / 2) :
    ∫⁻ b in Set.Ioi (0 : ℝ), pw β b = ENNReal.ofReal (1 / (1 - 2 * β)) := by
  rw [← lintegral_rpow_Ioc hβ', ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun b => ?_
  by_cases h : b ∈ Set.Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_Ioi.2 h.1), pw,
      Set.indicator_of_mem (by constructor <;> linarith [h.1, h.2]), abs_of_pos h.1]
  · rw [Set.indicator_of_notMem h]
    by_cases h0 : 0 < b
    · have h1 : b ∉ Set.Icc (-1 : ℝ) 1 := fun h' => h ⟨h0, h'.2⟩
      rw [Set.indicator_of_mem (Set.mem_Ioi.2 h0), pw, Set.indicator_of_notMem h1]
    · rw [Set.indicator_of_notMem fun h' => h0 h']

lemma lintegral_pw (hβ' : β < 1 / 2) : ∫⁻ x : ℝ, pw β x = 2 * ENNReal.ofReal (1 / (1 - 2 * β)) := by
  rw [← lintegral_add_compl (pw β) (measurableSet_Ioi (a := (0 : ℝ))), Set.compl_Ioi,
    ← setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))), two_mul]
  have h : ∫⁻ x in Set.Iio (0 : ℝ), pw β x = ∫⁻ x in Set.Ioi (0 : ℝ), pw β x := by
    rw [lintegral_Iio_exp, lintegral_Ioi_exp]
    simp only [pw_neg]
  rw [h, lintegral_pw_Ioi hβ']

/-- The constant of Step 2. -/
noncomputable def Cb (β : ℝ) : ℝ := 3 / (2 * (1 - 2 * β))

lemma Cb_nonneg (hβ' : β < 1 / 2) : 0 ≤ Cb β := by
  unfold Cb
  have : 0 < 1 - 2 * β := by linarith
  positivity

lemma rpow_two_mul {x : ℝ} (hx : 0 ≤ x) : x ^ (-(2 * β)) = x ^ (-β) * x ^ (-β) := by
  rw [show -(2 * β) = -β * 2 by ring, Real.rpow_mul hx, Real.rpow_two, sq]

omit [IsProbabilityMeasure μ] in
/-- One sign of the coefficient. -/
lemma one_sign (H : Hyp μ f β) (γ u : ℝ) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    ∫⁻ y, ENNReal.ofReal (f y) * ({y : ℝ | y ≤ u ∧ |γ + δ * Real.exp (y - u)| ≤ 1}.indicator
      (fun y => ENNReal.ofReal (Real.exp (y - u) * |γ + δ * Real.exp (y - u)| ^ (-β))) y)
      ≤ ENNReal.ofReal (f u) * ENNReal.ofReal (Cb β) := by
  have hβ' := H.lt_half
  set K : ℝ → ℝ≥0∞ := fun b => 2⁻¹ * (pw β b + pw β (γ + δ * b)) with hK
  have hpt : ∀ y, ENNReal.ofReal (f y) * ({y : ℝ | y ≤ u ∧ |γ + δ * Real.exp (y - u)| ≤ 1}.indicator
      (fun y => ENNReal.ofReal (Real.exp (y - u) * |γ + δ * Real.exp (y - u)| ^ (-β))) y)
        ≤ ENNReal.ofReal (f u) * (ENNReal.ofReal (Real.exp (y - u)) * K (Real.exp (y - u))) := by
    intro y
    by_cases hy : y ≤ u ∧ |γ + δ * Real.exp (y - u)| ≤ 1
    · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | y ≤ u ∧ |γ + δ * Real.exp (y - u)| ≤ 1} from hy)]
      set b := Real.exp (y - u) with hb
      have hb0 : 0 < b := Real.exp_pos _
      have hb1 : b ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hy.1])
      have hf : f y ≤ b ^ (-β) * f u := by
        have := H.add_log_le u hb0 hb1
        rwa [hb, Real.log_exp, ← hb, add_sub_cancel] at this
      have e1 : pw β b = ENNReal.ofReal (b ^ (-β) * b ^ (-β)) := by
        rw [pw, Set.indicator_of_mem (by constructor <;> linarith), abs_of_pos hb0,
          rpow_two_mul hb0.le]
      have e2 : pw β (γ + δ * b)
          = ENNReal.ofReal (|γ + δ * b| ^ (-β) * |γ + δ * b| ^ (-β)) := by
        rw [pw, Set.indicator_of_mem (abs_le.1 hy.2), rpow_two_mul (abs_nonneg _)]
      have p1 : 0 ≤ b ^ (-β) := Real.rpow_nonneg hb0.le _
      have p2 : 0 ≤ |γ + δ * b| ^ (-β) := Real.rpow_nonneg (abs_nonneg _) _
      have e3 : K b = ENNReal.ofReal ((b ^ (-β) * b ^ (-β)
          + |γ + δ * b| ^ (-β) * |γ + δ * b| ^ (-β)) / 2) := by
        simp only [hK]
        rw [e1, e2, ← ENNReal.ofReal_add (mul_nonneg p1 p1) (mul_nonneg p2 p2),
          ENNReal.ofReal_div_of_pos two_pos, ENNReal.div_eq_inv_mul, ENNReal.ofReal_ofNat]
      rw [e3, ← ENNReal.ofReal_mul (H.nonneg y), ← ENNReal.ofReal_mul hb0.le,
        ← ENNReal.ofReal_mul (H.nonneg u)]
      refine ENNReal.ofReal_le_ofReal ?_
      set p := b ^ (-β)
      set q := |γ + δ * b| ^ (-β)
      calc f y * (b * q) ≤ (p * f u) * (b * q) :=
            mul_le_mul_of_nonneg_right hf (mul_nonneg hb0.le p2)
        _ = f u * (b * (p * q)) := by ring
        _ ≤ f u * (b * ((p * p + q * q) / 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hb0.le) (H.nonneg u)
            nlinarith [sq_nonneg (p - q)]
    · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | y ≤ u ∧ |γ + δ * Real.exp (y - u)| ≤ 1} from hy),
        mul_zero]
      exact zero_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  rw [lintegral_sub_right_eq_self (fun y : ℝ => ENNReal.ofReal (Real.exp y) * K (Real.exp y)) u,
    ← lintegral_Ioi_exp]
  have hm : Measurable fun b : ℝ => pw β (γ + δ * b) :=
    measurable_pw.comp ((measurable_const_mul δ).const_add γ)
  simp only [hK]
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left measurable_pw, lintegral_pw_Ioi hβ']
  have h2 : ∫⁻ b in Set.Ioi (0 : ℝ), pw β (γ + δ * b) ≤ 2 * ENNReal.ofReal (1 / (1 - 2 * β)) := by
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    rw [← lintegral_pw hβ']
    rcases hδ with h | h
    · subst h
      simp_rw [one_mul]
      exact lintegral_add_left_eq_self (pw β) γ
    · subst h
      simp_rw [neg_one_mul, ← sub_eq_add_neg]
      exact lintegral_sub_left_eq_self (pw β) γ
  refine (mul_le_mul_right (add_le_add_right h2 _) _).trans (le_of_eq ?_)
  have hp : 0 < 1 - 2 * β := by linarith
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold Cb
  field_simp
  norm_num

omit [IsProbabilityMeasure μ] in
/-- Integrate the coefficient that pays for the factor `|R|`. -/
theorem lintegral_one_term (H : Hyp μ f β) (γ u : ℝ) {c : ℝ} (hc : |c| = Real.exp (-u)) :
    ∫⁻ t, {t : ℝ | |γ + c * t| ≤ 1 ∧ |t| ≤ Real.exp u}.indicator
      (fun t => ENNReal.ofReal (|c * t| * |γ + c * t| ^ (-β))) t ∂μ
      ≤ ENNReal.ofReal (f u * Cb β) := by
  set S : Set ℝ := {t : ℝ | |γ + c * t| ≤ 1 ∧ |t| ≤ Real.exp u} with hS
  have m1 : Measurable fun t : ℝ => γ + c * t := (measurable_const_mul c).const_add γ
  have mS : MeasurableSet S :=
    (measurableSet_le (continuous_abs.measurable.comp m1) measurable_const).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have mΦ : Measurable (S.indicator fun t => ENNReal.ofReal (|c * t| * |γ + c * t| ^ (-β))) :=
    ((continuous_abs.measurable.comp (measurable_const_mul c)).mul
      ((continuous_abs.measurable.comp m1).pow_const _)).ennreal_ofReal.indicator mS
  rw [H.lintegral_law mΦ]
  simp_rw [mul_add]
  rw [lintegral_add_left (show Measurable fun y => ENNReal.ofReal (f y) *
    S.indicator (fun t => ENNReal.ofReal (|c * t| * |γ + c * t| ^ (-β))) (Real.exp y) from
      H.meas.ennreal_ofReal.mul (mΦ.comp Real.measurable_exp))]
  have key : ∀ δ σ : ℝ, (δ = 1 ∨ δ = -1) → (σ = 1 ∨ σ = -1) → c * σ = δ * Real.exp (-u) →
      ∫⁻ y, ENNReal.ofReal (f y) * S.indicator
        (fun t => ENNReal.ofReal (|c * t| * |γ + c * t| ^ (-β))) (σ * Real.exp y)
        ≤ ENNReal.ofReal (f u) * ENNReal.ofReal (Cb β) := by
    intro δ σ hδ hσ hcs
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (one_sign H γ u hδ)
    congr 1
    have e1 : c * (σ * Real.exp y) = δ * Real.exp (y - u) := by
      rw [← mul_assoc, hcs, mul_assoc, ← Real.exp_add]; ring_nf
    have e2 : |σ * Real.exp y| = Real.exp y := by
      rcases hσ with h | h <;> simp [h]
    have e3 : |δ * Real.exp (y - u)| = Real.exp (y - u) := by
      rcases hδ with h | h <;> simp [h]
    have e4 : σ * Real.exp y ∈ S ↔ y ∈ {y : ℝ | y ≤ u ∧ |γ + δ * Real.exp (y - u)| ≤ 1} := by
      simp only [hS, Set.mem_ofPred_eq, e1, e2, Real.exp_le_exp]
      exact and_comm
    by_cases h : σ * Real.exp y ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e4.1 h), e1, e3]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (e4.2 h')]
  have hc' : c = Real.exp (-u) ∨ c = -Real.exp (-u) := by
    rcases abs_cases c with h | h
    · exact Or.inl (h.1.symm.trans hc)
    · exact Or.inr (by linarith [h.1.symm.trans hc])
  have k1 : ∫⁻ y, ENNReal.ofReal (f y) * S.indicator
      (fun t => ENNReal.ofReal (|c * t| * |γ + c * t| ^ (-β))) (Real.exp y)
        ≤ ENNReal.ofReal (f u) * ENNReal.ofReal (Cb β) := by
    rcases hc' with h | h
    · simpa only [one_mul] using key 1 1 (Or.inl rfl) (Or.inl rfl) (by rw [h]; ring)
    · simpa only [one_mul] using key (-1) 1 (Or.inr rfl) (Or.inl rfl) (by rw [h]; ring)
  have k2 : ∫⁻ y, ENNReal.ofReal (f y) * S.indicator
      (fun t => ENNReal.ofReal (|c * t| * |γ + c * t| ^ (-β))) (-Real.exp y)
        ≤ ENNReal.ofReal (f u) * ENNReal.ofReal (Cb β) := by
    rcases hc' with h | h
    · simpa only [neg_one_mul] using key (-1) (-1) (Or.inr rfl) (Or.inr rfl) (by rw [h]; ring)
    · simpa only [neg_one_mul] using key 1 (-1) (Or.inl rfl) (Or.inr rfl) (by rw [h]; ring)
  refine (mul_le_mul_right (add_le_add k1 k2) _).trans (le_of_eq ?_)
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
    ENNReal.ofReal_mul (H.nonneg u)]

/-! ### Boxes -/

omit [IsProbabilityMeasure μ] in
lemma measure_abs_le (H : Hyp μ f β) (u : ℝ) : μ {t | |t| ≤ Real.exp u} = logLaw μ (Set.Iic u) := by
  rw [Measure.map_apply measurable_log_abs measurableSet_Iic]
  refine measure_congr ?_
  filter_upwards [H.ae_ne_zero] with t ht
  exact (Real.log_le_iff_le_exp (abs_pos.2 ht)).symm

lemma pi_box' (J : Finset (Fin (n + 1))) (S : Fin (n + 1) → Set ℝ) :
    (Measure.pi fun _ : Fin (n + 1) => μ) {a | ∀ l ∈ J, a l ∈ S l} = ∏ l ∈ J, μ (S l) := by
  classical
  have e : {y : Fin (n + 1) → ℝ | ∀ l ∈ J, y l ∈ S l}
      = Set.pi Set.univ fun l => if l ∈ J then S l else Set.univ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff]
    refine forall_congr' fun l => ?_
    by_cases hl : l ∈ J <;> simp [hl]
  rw [e, Measure.pi_pi]
  have e2 : ∀ l, μ (if l ∈ J then S l else Set.univ) = if l ∈ J then μ (S l) else 1 := by
    intro l; split_ifs <;> simp
  simp_rw [e2]
  rw [prod_ite_mem, univ_inter]

/-- All other terms are at most as large as the largest one. -/
def Qs (J : Finset (Fin (n + 1))) (u : Fin (n + 1) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {a | ∀ l ∈ J, |a l| ≤ Real.exp (u l)}

lemma measurableSet_Qs (J : Finset (Fin (n + 1))) (u : Fin (n + 1) → ℝ) :
    MeasurableSet (Qs J u) := by
  have e : Qs J u = ⋂ l ∈ J, {a : Fin (n + 1) → ℝ | |a l| ≤ Real.exp (u l)} := by
    ext y; simp [Qs]
  rw [e]
  exact MeasurableSet.biInter J.countable_toSet fun l _ =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply l)) measurable_const

lemma measure_Qs (H : Hyp μ f β) (J : Finset (Fin (n + 1))) (u : Fin (n + 1) → ℝ) :
    (Measure.pi fun _ : Fin (n + 1) => μ) (Qs J u) = ∏ l ∈ J, logLaw μ (Set.Iic (u l)) := by
  have h := pi_box' (μ := μ) J fun l => {t : ℝ | |t| ≤ Real.exp (u l)}
  simp only [Set.mem_ofPred_eq] at h
  exact h.trans (prod_congr rfl fun l _ => measure_abs_le H (u l))

/-- The sum of the other terms. -/
def Rs (J : Finset (Fin (n + 1))) (c a : Fin (n + 1) → ℝ) : ℝ := ∑ l ∈ J, c l * a l

lemma measurable_coord (c : ℝ) (l : Fin (n + 1)) :
    Measurable fun a : Fin (n + 1) → ℝ => c * a l := by fun_prop

lemma measurable_Rs (J : Finset (Fin (n + 1))) (c : Fin (n + 1) → ℝ) : Measurable (Rs J c) :=
  Finset.measurable_fun_sum _ fun l _ => measurable_coord (c l) l

lemma Rs_update {J : Finset (Fin (n + 1))} {l : Fin (n + 1)} (hl : l ∈ J) (c a : Fin (n + 1) → ℝ)
    (t : ℝ) : Rs J c (Function.update a l t) = Rs (J.erase l) c a + c l * t := by
  unfold Rs
  rw [← sum_erase_add _ _ hl, Function.update_self]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hr)]

lemma Qs_update {J : Finset (Fin (n + 1))} {l : Fin (n + 1)} (hl : l ∈ J) (u a : Fin (n + 1) → ℝ)
    (t : ℝ) : Function.update a l t ∈ Qs J u ↔ |t| ≤ Real.exp (u l) ∧ a ∈ Qs (J.erase l) u := by
  simp only [Qs, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨by simpa using h l hl, fun r hr => ?_⟩
    have := h r (mem_of_mem_erase hr)
    rwa [Function.update_of_ne (ne_of_mem_erase hr)] at this
  · rintro ⟨h1, h2⟩ r hr
    by_cases e : r = l
    · subst e; simpa using h1
    · rw [Function.update_of_ne e]
      exact h2 r (mem_erase.2 ⟨e, hr⟩)

lemma measure_Rs_zero (H : Hyp μ f β) {J : Finset (Fin (n + 1))} (hJ : J.Nonempty)
    {c : Fin (n + 1) → ℝ} (hc : ∀ l, c l ≠ 0) :
    (Measure.pi fun _ : Fin (n + 1) => μ) {a | Rs J c a = 0} = 0 := by
  obtain ⟨l, hl⟩ := hJ
  have mS : MeasurableSet {a : Fin (n + 1) → ℝ | Rs J c a = 0} :=
    measurable_Rs J c (measurableSet_singleton 0)
  rw [← lintegral_indicator_one mS, lintegral_update (measurable_one.indicator mS) l]
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  have h : ∀ᵐ t ∂μ, t ≠ -Rs (J.erase l) c a / c l := by
    rw [ae_iff]; simpa using H.singleton _
  filter_upwards [h] with t ht
  refine Set.indicator_of_notMem (fun h1 => ht ?_) _
  have h2 : Rs J c (Function.update a l t) = 0 := h1
  rw [Rs_update hl] at h2
  rw [eq_div_iff (hc l)]
  linarith

/-- The sum of the other terms is negative with probability at most one half. -/
lemma measure_Rs_nonpos (H : Hyp μ f β) {J : Finset (Fin (n + 1))} (hJ : J.Nonempty)
    {c : Fin (n + 1) → ℝ} (hc : ∀ l, c l ≠ 0) (u : Fin (n + 1) → ℝ) :
    (Measure.pi fun _ : Fin (n + 1) => μ) ({a | Rs J c a ≤ 0} ∩ Qs J u)
      ≤ 2⁻¹ * ∏ l ∈ J, logLaw μ (Set.Iic (u l)) := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hP
  have mR := measurable_Rs J c
  have mQ := measurableSet_Qs J u
  have mneg : MeasurableSet ({a | Rs J c a < 0} ∩ Qs J u) :=
    (measurableSet_lt mR measurable_const).inter mQ
  have mpos : MeasurableSet ({a | 0 < Rs J c a} ∩ Qs J u) :=
    (measurableSet_lt measurable_const mR).inter mQ
  have hmp : MeasurePreserving (fun (a : Fin (n + 1) → ℝ) l => -a l) P P :=
    measurePreserving_pi (fun _ : Fin (n + 1) => μ) (fun _ : Fin (n + 1) => μ)
      (f := fun _ x => -x) fun _ => ⟨measurable_neg, H.symm⟩
  have e1 : P ({a | Rs J c a < 0} ∩ Qs J u) = P ({a | 0 < Rs J c a} ∩ Qs J u) := by
    rw [← hmp.measure_preimage mpos.nullMeasurableSet]
    congr 1
    ext a
    have h1 : Rs J c (fun l => -a l) = -Rs J c a := by
      simp [Rs, mul_neg, sum_neg_distrib]
    have h2 : (fun l => -a l) ∈ Qs J u ↔ a ∈ Qs J u := by simp [Qs]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, h1, h2, neg_pos]
  have h2 : 2 * P ({a | Rs J c a < 0} ∩ Qs J u) ≤ P (Qs J u) := by
    rw [two_mul]
    nth_rewrite 2 [e1]
    rw [← measure_union _ mpos]
    · exact measure_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
    · refine Set.disjoint_left.2 fun a h1 h2 => ?_
      exact lt_asymm (show Rs J c a < 0 from h1.1) h2.1
  have h3 : P ({a | Rs J c a ≤ 0} ∩ Qs J u) ≤ P ({a | Rs J c a < 0} ∩ Qs J u) := by
    have h4 : {a | Rs J c a ≤ 0} ∩ Qs J u ⊆ ({a | Rs J c a < 0} ∩ Qs J u) ∪ {a | Rs J c a = 0} := by
      rintro a ⟨h5, h6⟩
      rcases lt_or_eq_of_le (show Rs J c a ≤ 0 from h5) with h | h
      · exact Or.inl ⟨h, h6⟩
      · exact Or.inr h
    refine (measure_mono h4).trans ((measure_union_le _ _).trans ?_)
    rw [measure_Rs_zero H hJ hc, add_zero]
  refine h3.trans ?_
  rw [← measure_Qs H]
  calc P ({a | Rs J c a < 0} ∩ Qs J u) = 2⁻¹ * (2 * P ({a | Rs J c a < 0} ∩ Qs J u)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ _ := by gcongr

/-- The elementary inequality that replaces the split at `R = -1/2`. -/
lemma rpow_le_one_add (hβ : 0 < β) (hβ' : β < 1 / 2) {R : ℝ} (h0 : 1 + R ≠ 0) (h1 : |1 + R| ≤ 1) :
    |1 + R| ^ (-β) ≤ 1 + |R| * |1 + R| ^ (-β) := by
  have hR : R ≤ 0 := by linarith [(abs_le.1 h1).2]
  have ht : 0 < |1 + R| := abs_pos.2 h0
  have hp : 0 ≤ |1 + R| ^ (-β) := Real.rpow_nonneg ht.le _
  rw [abs_of_nonpos hR]
  rcases le_or_gt R (-1) with h | h
  · nlinarith
  · have e : |1 + R| = 1 + R := abs_of_pos (by linarith)
    have h2 : (1 + R) * (1 + R) ^ (-β) ≤ 1 := by
      have h3 : (1 + R) * (1 + R) ^ (-β) = (1 + R) ^ (1 + -β) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]
      rw [h3]
      exact Real.rpow_le_one (by linarith) (by linarith) (by linarith)
    rw [e]
    linarith

/-- **Step 2.** -/
theorem half2 (H : Hyp μ f β) {J : Finset (Fin (n + 1))} (hJ : J.Nonempty) (u0 : ℝ)
    (u : Fin (n + 1) → ℝ) {c : Fin (n + 1) → ℝ} (hc : ∀ l, |c l| = Real.exp (-u l)) :
    ∫⁻ a, ({a | 1 + Rs J c a ≠ 0 ∧ |1 + Rs J c a| ≤ 1} ∩ Qs J u).indicator
      (fun a => ENNReal.ofReal (f (u0 + Real.log |1 + Rs J c a|))) a
        ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ ENNReal.ofReal (f u0) * (2⁻¹ * ∏ l ∈ J, logLaw μ (Set.Iic (u l))
        + ∑ l ∈ J, ENNReal.ofReal (f (u l) * Cb β) * ∏ r ∈ J.erase l, logLaw μ (Set.Iic (u r))) := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hP
  have hc0 : ∀ l, c l ≠ 0 := fun l h => by
    have := hc l
    rw [h, abs_zero] at this
    exact (Real.exp_pos _).ne this
  have mR := measurable_Rs J c
  have mQ := measurableSet_Qs J u
  have m1R : Measurable fun a => |1 + Rs J c a| :=
    continuous_abs.measurable.comp (mR.const_add 1)
  set S1 : Set (Fin (n + 1) → ℝ) := {a | Rs J c a ≤ 0} ∩ Qs J u with hS1
  set S2 : Set (Fin (n + 1) → ℝ) := {a | |1 + Rs J c a| ≤ 1} ∩ Qs J u with hS2
  have mS1 : MeasurableSet S1 := (measurableSet_le mR measurable_const).inter mQ
  have mS2 : MeasurableSet S2 := (measurableSet_le m1R measurable_const).inter mQ
  set W : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun l => S2.indicator
    fun a => ENNReal.ofReal (|c l * a l| * |1 + Rs J c a| ^ (-β)) with hW
  have mW : ∀ l, Measurable (W l) := fun l =>
    ((continuous_abs.measurable.comp (measurable_coord (c l) l)).mul
      (m1R.pow_const _)).ennreal_ofReal.indicator mS2
  have hpt : ∀ a, ({a | 1 + Rs J c a ≠ 0 ∧ |1 + Rs J c a| ≤ 1} ∩ Qs J u).indicator
      (fun a => ENNReal.ofReal (f (u0 + Real.log |1 + Rs J c a|))) a
        ≤ ENNReal.ofReal (f u0) * (S1.indicator 1 a + ∑ l ∈ J, W l a) := by
    intro a
    by_cases ha : a ∈ {a | 1 + Rs J c a ≠ 0 ∧ |1 + Rs J c a| ≤ 1} ∩ Qs J u
    · rw [Set.indicator_of_mem ha]
      obtain ⟨⟨h0, h1⟩, h2⟩ := ha
      have hR : Rs J c a ≤ 0 := by linarith [(abs_le.1 h1).2]
      have ht : 0 < |1 + Rs J c a| := abs_pos.2 h0
      have hp : 0 ≤ |1 + Rs J c a| ^ (-β) := Real.rpow_nonneg ht.le _
      have hw : ∀ l, W l a = ENNReal.ofReal (|c l * a l| * |1 + Rs J c a| ^ (-β)) := fun l =>
        Set.indicator_of_mem (show a ∈ S2 from ⟨h1, h2⟩) _
      rw [Set.indicator_of_mem (show a ∈ S1 from ⟨hR, h2⟩), Pi.one_apply]
      simp_rw [hw]
      rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (abs_nonneg _) hp,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
          (sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) hp), ← ENNReal.ofReal_mul (H.nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((H.add_log_le u0 ht h1).trans ?_)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ((rpow_le_one_add H.pos H.lt_half h0 h1).trans ?_) (H.nonneg _)
      rw [← sum_mul]
      refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ hp) _
      exact abs_sum_le_sum_abs _ _
    · rw [Set.indicator_of_notMem ha]
      exact zero_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (measurable_one.indicator mS1), lintegral_indicator_one mS1,
    lintegral_finsetSum _ fun l _ => mW l]
  refine mul_le_mul_right (add_le_add (measure_Rs_nonpos H hJ hc0 u) (sum_le_sum fun l hl => ?_)) _
  rw [lintegral_update (mW l) l, ← measure_Qs H, ← lintegral_indicator_one (measurableSet_Qs _ _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  by_cases ha : a ∈ Qs (J.erase l) u
  · rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one]
    refine le_trans (lintegral_mono fun t => ?_)
      (lintegral_one_term H (1 + Rs (J.erase l) c a) (u l) (hc l))
    simp only [hW]
    by_cases h : Function.update a l t ∈ S2
    · have h' : |1 + Rs J c (Function.update a l t)| ≤ 1 := h.1
      have h3 := (Qs_update hl u a t).1 h.2
      rw [Set.indicator_of_mem h, Function.update_self]
      rw [Rs_update hl, ← add_assoc] at h' ⊢
      rw [Set.indicator_of_mem (show t ∈ {t : ℝ | |1 + Rs (J.erase l) c a + c l * t| ≤ 1 ∧
        |t| ≤ Real.exp (u l)} from ⟨h', h3.1⟩)]
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  · rw [Set.indicator_of_notMem ha, mul_zero, nonpos_iff_eq_zero]
    refine (lintegral_congr fun t => ?_).trans lintegral_zero
    have h : Function.update a l t ∉ S2 := fun h => ha ((Qs_update hl u a t).1 h.2).2
    exact Set.indicator_of_notMem h _

end Shepp.Hull
