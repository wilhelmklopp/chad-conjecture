import Shepp.Hull.Few

/-!
# The laws of Theorem D

`logLaw μ` is the law of `log |a|` if `a` has the law `μ`. `Hyp μ f β` collects the assumptions of
Theorem D without the one on `f / T`.
-/

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace Shepp.Hull

/-- The law of `log |a|`. -/
noncomputable abbrev logLaw (μ : Measure ℝ) : Measure ℝ := μ.map fun x => Real.log |x|

/-- The assumptions of Theorem D without (i). -/
structure Hyp (μ : Measure ℝ) (f : ℝ → ℝ) (β : ℝ) : Prop where
  symm : μ.map (fun x => -x) = μ
  nonneg : ∀ u, 0 ≤ f u
  meas : Measurable f
  dens : logLaw μ = volume.withDensity fun u => ENNReal.ofReal (f u)
  pos : 0 < β
  lt_half : β < 1 / 2
  mono : Monotone fun u => Real.exp (β * u) * f u

lemma measurable_log_abs : Measurable fun x : ℝ => Real.log |x| :=
  Real.measurable_log.comp continuous_abs.measurable

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {β : ℝ}

instance : IsProbabilityMeasure (logLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_log_abs.aemeasurable).2 inferInstance

/-- The substitution `x = exp y` on the positive half line. -/
lemma lintegral_Ioi_exp (G : ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.Ioi (0 : ℝ), G x = ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp y) * G (Real.exp y) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.univ) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn G
  rw [Set.image_univ, Real.range_exp, setLIntegral_univ] at h
  simpa only [Real.abs_exp] using h

/-- The substitution `x = - exp y` on the negative half line. -/
lemma lintegral_Iio_exp (G : ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.Iio (0 : ℝ), G x = ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp y) * G (-Real.exp y) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.univ) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).neg.hasDerivWithinAt)
    (neg_injective.comp Real.exp_injective).injOn G
  have e : (-Real.exp) '' Set.univ = Set.Iio 0 := by
    ext x
    simp only [Set.image_univ, Set.mem_range, Pi.neg_apply, Set.mem_Iio]
    constructor
    · rintro ⟨y, rfl⟩
      exact neg_lt_zero.2 (Real.exp_pos y)
    · intro hx
      exact ⟨Real.log (-x), by rw [Real.exp_log (neg_pos.2 hx), neg_neg]⟩
  have h' : ∫⁻ x in (-Real.exp) '' Set.univ, G x
      = ∫⁻ x in Set.univ, ENNReal.ofReal |-Real.exp x| * G (-Real.exp x) := h
  rw [e, setLIntegral_univ] at h'
  simpa only [abs_neg, Real.abs_exp] using h'

namespace Hyp

variable (H : Hyp μ f β)

include H

omit [IsProbabilityMeasure μ] in
lemma logLaw_singleton (x : ℝ) : logLaw μ {x} = 0 := by
  rw [H.dens]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

omit [IsProbabilityMeasure μ] in
lemma singleton (x : ℝ) : μ {x} = 0 := by
  have h := H.logLaw_singleton (Real.log |x|)
  rw [Measure.map_apply measurable_log_abs (measurableSet_singleton _)] at h
  exact measure_mono_null (fun y hy => by
    rw [Set.mem_singleton_iff.1 hy]; rfl) h

omit [IsProbabilityMeasure μ] in
lemma ae_ne_zero : ∀ᵐ x ∂μ, x ≠ 0 := by
  rw [ae_iff]
  simpa using H.singleton 0

omit [IsProbabilityMeasure μ] in
lemma lintegral_neg {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) : ∫⁻ x, Φ (-x) ∂μ = ∫⁻ x, Φ x ∂μ := by
  conv_rhs => rw [← H.symm]
  exact (lintegral_map hΦ measurable_neg).symm

omit [IsProbabilityMeasure μ] in
/-- The law of `a` in terms of the density of `log |a|`. -/
theorem lintegral_law {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) : ∫⁻ x, Φ x ∂μ
    = 2⁻¹ * ∫⁻ y, ENNReal.ofReal (f y) * (Φ (Real.exp y) + Φ (-Real.exp y)) := by
  set Ψ : ℝ → ℝ≥0∞ := fun y => Φ (Real.exp y) + Φ (-Real.exp y) with hΨ
  have mΨ : Measurable Ψ := (hΦ.comp Real.measurable_exp).add (hΦ.comp Real.measurable_exp.neg)
  have h1 : 2 * ∫⁻ x, Φ x ∂μ = ∫⁻ y, ENNReal.ofReal (f y) * Ψ y := by
    calc 2 * ∫⁻ x, Φ x ∂μ = ∫⁻ x, Φ x ∂μ + ∫⁻ x, Φ (-x) ∂μ := by
          rw [H.lintegral_neg hΦ, two_mul]
      _ = ∫⁻ x, (Φ x + Φ (-x)) ∂μ := (lintegral_add_left hΦ _).symm
      _ = ∫⁻ x, Ψ (Real.log |x|) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [H.ae_ne_zero] with x hx
          simp only [hΨ, Real.exp_log (abs_pos.2 hx)]
          rcases lt_or_gt_of_ne hx with h | h
          · rw [abs_of_neg h, neg_neg, add_comm]
          · rw [abs_of_pos h]
      _ = ∫⁻ y, Ψ y ∂(logLaw μ) := (lintegral_map mΨ measurable_log_abs).symm
      _ = ∫⁻ y, ENNReal.ofReal (f y) * Ψ y := by
          rw [H.dens, lintegral_withDensity_eq_lintegral_mul _ H.meas.ennreal_ofReal mΨ]
          rfl
  rw [← h1, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

omit [IsProbabilityMeasure μ] in
/-- The density of the law of `a`. -/
theorem lintegral_law' {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) : ∫⁻ x, Φ x ∂μ
    = 2⁻¹ * ∫⁻ x, ENNReal.ofReal (f (Real.log |x|) / |x|) * Φ x := by
  rw [H.lintegral_law hΦ]
  congr 1
  set G : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f (Real.log |x|) / |x|) * Φ x with hG
  have mG : Measurable G := ((H.meas.comp measurable_log_abs).div
    continuous_abs.measurable).ennreal_ofReal.mul hΦ
  rw [← lintegral_add_compl G (measurableSet_Ioi (a := (0 : ℝ))), Set.compl_Ioi,
    ← setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))), lintegral_Ioi_exp, lintegral_Iio_exp,
    ← lintegral_add_left (show Measurable fun y => ENNReal.ofReal (Real.exp y) * G (Real.exp y) from
      Real.measurable_exp.ennreal_ofReal.mul (mG.comp Real.measurable_exp))]
  refine lintegral_congr fun y => ?_
  have h1 : ENNReal.ofReal (Real.exp y) * ENNReal.ofReal (f y / Real.exp y) = ENNReal.ofReal (f y) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos y).le, mul_div_cancel₀ _ (Real.exp_pos y).ne']
  simp only [hG, abs_neg, Real.abs_exp, Real.log_exp]
  rw [← mul_assoc, ← mul_assoc, h1, mul_add]

omit [IsProbabilityMeasure μ] in
lemma add_log_le (u : ℝ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    f (u + Real.log t) ≤ t ^ (-β) * f u := by
  have h := H.mono (show u + Real.log t ≤ u by linarith [Real.log_nonpos h0.le h1])
  simp only at h
  have e : Real.exp (β * (u + Real.log t)) = Real.exp (β * u) * t ^ β := by
    rw [Real.rpow_def_of_pos h0, ← Real.exp_add]; ring_nf
  rw [e, mul_assoc] at h
  have h2 := le_of_mul_le_mul_left h (Real.exp_pos _)
  rw [Real.rpow_neg h0.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos h0 _), mul_comm]
  exact h2

lemma le_two_T (u : ℝ) : f u ≤ 2 * T (logLaw μ) u := by
  have h1 : ENNReal.ofReal (Real.exp (-β) * f u) ≤ ENNReal.ofReal (T (logLaw μ) u) := by
    rw [ofReal_T]
    conv_rhs => rw [H.dens]
    rw [withDensity_apply _ measurableSet_Ioi]
    calc ENNReal.ofReal (Real.exp (-β) * f u)
        = ∫⁻ _ in Set.Ioc u (u + 1), ENNReal.ofReal (Real.exp (-β) * f u) := by
          rw [setLIntegral_const, Real.volume_Ioc]; simp
      _ ≤ ∫⁻ w in Set.Ioc u (u + 1), ENNReal.ofReal (f w) := by
          refine setLIntegral_mono' measurableSet_Ioc fun w hw => ENNReal.ofReal_le_ofReal ?_
          have h := H.mono hw.1.le
          simp only at h
          have h2 : Real.exp (β * w) ≤ Real.exp (β * u) * Real.exp β := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            nlinarith [hw.2, H.pos]
          have h3 := h.trans (mul_le_mul_of_nonneg_right h2 (H.nonneg w))
          rw [mul_assoc] at h3
          have h4 := le_of_mul_le_mul_left h3 (Real.exp_pos _)
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
          exact h4
      _ ≤ _ := lintegral_mono_set fun w hw => hw.1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (T_nonneg _ u)).1 h1
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h2
  have h3 : Real.exp β ≤ 2 := by
    have h4 : Real.exp β * Real.exp β ≤ Real.exp 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [H.lt_half])
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos β]
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (T_nonneg _ u))

/-- The heights are not bounded above. -/
lemma T_pos (u : ℝ) : 0 < T (logLaw μ) u := by
  by_contra hc
  have hz : ∀ w, u ≤ w → f w = 0 := by
    intro w hw
    have h1 := H.le_two_T w
    have h2 := T_antitone (logLaw μ) hw
    exact le_antisymm (by linarith [not_lt.1 hc]) (H.nonneg w)
  have hz' : ∀ w, f w = 0 := by
    intro w
    rcases le_total u w with h | h
    · exact hz w h
    · have h1 := H.mono h
      simp only [hz u le_rfl, mul_zero] at h1
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)) (H.nonneg w)
  have h3 : logLaw μ Set.univ = 0 := by
    rw [H.dens]
    simp [hz']
  rw [measure_univ] at h3
  exact one_ne_zero h3

end Hyp

end Shepp.Hull
