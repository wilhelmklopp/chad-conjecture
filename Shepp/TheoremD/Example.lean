import Shepp.TheoremD.Main

/-!
# The assumptions of Theorem D can be satisfied

`log |a|` with the density `8 / u ^ 2` on `[8, ∞)` and a fair sign, `β = 1/4`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Shepp.Hull.Example

noncomputable def dens (u : ℝ) : ℝ := (Ici (8 : ℝ)).indicator (fun u => 8 / u ^ 2) u

lemma dens_nonneg (u : ℝ) : 0 ≤ dens u := indicator_nonneg (fun u _ => by positivity) u

lemma measurable_dens : Measurable dens := by
  have h : Measurable fun u : ℝ => 8 / u ^ 2 := by fun_prop
  exact h.indicator measurableSet_Ici

/-- The law of `log |a|`. -/
noncomputable def lawY : Measure ℝ := volume.withDensity fun u => ENNReal.ofReal (dens u)

lemma lawY_Ioi {u : ℝ} (hu : 8 ≤ u) : lawY (Ioi u) = ENNReal.ofReal (8 / u) := by
  have hu0 : 0 < u := by linarith
  have e : ∀ w ∈ Ioi u, dens w = 8 * w ^ (-2 : ℝ) := by
    intro w hw
    have hw' : u < w := hw
    rw [dens, indicator_of_mem (show w ∈ Ici (8 : ℝ) from hu.trans hw'.le),
      Real.rpow_neg (by linarith), Real.rpow_two, div_eq_mul_inv]
  have hi : IntegrableOn (fun w : ℝ => 8 * w ^ (-2 : ℝ)) (Ioi u) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hu0).const_mul 8
  rw [lawY, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_congr_fun measurableSet_Ioi (g := fun w => ENNReal.ofReal (8 * w ^ (-2 : ℝ)))
      (fun w hw => by simp only [e w hw]),
    ← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun w hw => by
        have : 0 < w := hu0.trans hw
        positivity)), integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hu0]
  congr 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

instance : IsProbabilityMeasure lawY := ⟨by
  have h0 : lawY (Iic 8) = 0 := by
    rw [lawY, withDensity_apply _ measurableSet_Iic, ← setLIntegral_congr (Iio_ae_eq_Iic (a := (8 : ℝ))),
      setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0) (fun w hw => by
        have h : w ∉ Ici (8 : ℝ) := fun h => absurd (mem_Iio.1 hw) (not_lt.2 (mem_Ici.1 h))
        simp only [dens, indicator_of_notMem h, ENNReal.ofReal_zero])]
    exact lintegral_zero
  rw [← Iic_union_Ioi (a := (8 : ℝ)), measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, h0,
    lawY_Ioi le_rfl]
  norm_num⟩

/-- The law of `a`. -/
noncomputable def lawA : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • lawY.map Real.exp + (2⁻¹ : ℝ≥0∞) • lawY.map fun y => -Real.exp y

lemma measurable_nexp : Measurable fun y : ℝ => -Real.exp y := Real.measurable_exp.neg

instance : IsProbabilityMeasure lawA := ⟨by
  simp only [lawA, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Measure.map_apply Real.measurable_exp MeasurableSet.univ,
    Measure.map_apply measurable_nexp MeasurableSet.univ, preimage_univ, preimage_univ, measure_univ,
    mul_one, ENNReal.inv_two_add_inv_two]⟩

lemma symm : lawA.map (fun x => -x) = lawA := by
  rw [lawA, Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul,
    Measure.map_map measurable_neg Real.measurable_exp, Measure.map_map measurable_neg measurable_nexp,
    add_comm]
  · congr 3
    funext y
    simp
  · exact measurable_neg.aemeasurable
  · exact measurable_neg.aemeasurable

lemma logLaw_lawA : lawA.map (fun x => Real.log |x|) = lawY := by
  have h1 : (fun x : ℝ => Real.log |x|) ∘ Real.exp = id := by funext y; simp
  have h2 : ((fun x : ℝ => Real.log |x|) ∘ fun y => -Real.exp y) = id := by funext y; simp
  rw [lawA, Measure.map_add _ _ measurable_log_abs, Measure.map_smul, Measure.map_smul,
    Measure.map_map measurable_log_abs Real.measurable_exp,
    Measure.map_map measurable_log_abs measurable_nexp, h1, h2, Measure.map_id, ← add_smul,
    ENNReal.inv_two_add_inv_two, one_smul]
  · exact measurable_log_abs.aemeasurable
  · exact measurable_log_abs.aemeasurable

lemma mono : Monotone fun u => Real.exp (1 / 4 * u) * dens u := by
  intro u v huv
  simp only
  by_cases hu : 8 ≤ u
  swap
  · rw [dens, indicator_of_notMem (show u ∉ Ici (8 : ℝ) from hu), mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (dens_nonneg v)
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  rw [dens, dens, indicator_of_mem (show u ∈ Ici (8 : ℝ) from hu),
    indicator_of_mem (show v ∈ Ici (8 : ℝ) from hu.trans huv)]
  have h1 : v ≤ u * Real.exp ((v - u) / 8) := by
    have h2 := Real.add_one_le_exp ((v - u) / 8)
    nlinarith [mul_le_mul_of_nonneg_left h2 hu0.le]
  have h3 : v ^ 2 ≤ u ^ 2 * Real.exp ((v - u) / 4) := by
    have h4 : Real.exp ((v - u) / 4) = Real.exp ((v - u) / 8) ^ 2 := by
      rw [← Real.exp_natCast_mul]; ring_nf
    rw [h4, ← mul_pow]
    exact pow_le_pow_left₀ hv0.le h1 2
  have h5 : Real.exp (1 / 4 * v) = Real.exp (1 / 4 * u) * Real.exp ((v - u) / 4) := by
    rw [← Real.exp_add]; ring_nf
  rw [h5, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h3 (mul_pos (Real.exp_pos (1 / 4 * u)) (show (0 : ℝ) < 8 by
    norm_num)).le
  linarith

lemma ratio : Tendsto (fun u => dens u / T (lawA.map fun x => Real.log |x|) u) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero (𝕜 := ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop 8] with u hu
  have hu0 : 0 < u := by linarith
  rw [logLaw_lawA, T, measureReal_def, lawY_Ioi hu, ENNReal.toReal_ofReal (by positivity), dens,
    indicator_of_mem (show u ∈ Ici (8 : ℝ) from hu)]
  field_simp

/-- The assumptions of Theorem D hold for this law, so Theorem D says something about it. -/
theorem example_applies :
    (∃ e : ℕ → ℝ, e =o[atTop] (fun n : ℕ => Real.log n) ∧
      ∀ n, expectedZeros lawA n ≤ expectedEdges (lawA.map fun x => Real.log |x|) n + e n) ∧
    liminf (fun n : ℕ => ((expectedZeros lawA n / Real.log n : ℝ) : EReal)) atTop ≤ 1 :=
  ⟨expectedZeros_le_expectedEdges lawA symm dens_nonneg measurable_dens logLaw_lawA ratio
      (by norm_num) (by norm_num) mono,
    liminf_expectedZeros_le lawA symm dens_nonneg measurable_dens logLaw_lawA ratio
      (by norm_num) (by norm_num) mono⟩

end Shepp.Hull.Example
