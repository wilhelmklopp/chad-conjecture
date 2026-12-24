import Shepp.Ceiling.Basic

/-! # Sums of independent uniform variables -/

open MeasureTheory Finset

namespace Shepp.Density

variable {m N : ℕ}

theorem measurable_lin (b : Fin N → ℝ) : Measurable (lin b) := by
  unfold lin
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _

theorem lin_neg (b u : Fin N → ℝ) : lin b (-u) = -lin b u := by
  simp [lin, Finset.sum_neg_distrib]

/-- The cube is symmetric. -/
theorem cube_real_neg (n : ℕ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (cube n).real {u | -u ∈ S} = (cube n).real S :=
  (Measure.measurePreserving_neg (cube n)).measureReal_preimage hS.nullMeasurableSet

/-- The law of `c t + r`, `t` uniform. -/
theorem unif_affine {c : ℝ} (hc : 0 < c) (r : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    unif {t | c * t + r ∈ A}
      = ENNReal.ofReal (2 * c)⁻¹ * volume (A ∩ {x | |x - r| ≤ c}) := by
  have hmeas : MeasurableSet {t : ℝ | c * t + r ∈ A} := by
    have : Measurable fun t : ℝ => c * t + r := (measurable_id.const_mul c).add_const r
    exact this hA
  have hset : {t : ℝ | c * t + r ∈ A} ∩ Set.Icc (-1) 1
      = (fun t => c * t) ⁻¹' ((fun y => y + r) ⁻¹' (A ∩ {x | |x - r| ≤ c})) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_preimage]
    have : |c * t + r - r| ≤ c ↔ -1 ≤ t ∧ t ≤ 1 := by
      rw [add_sub_cancel_right, abs_mul, abs_of_pos hc, mul_le_iff_le_one_right hc, abs_le]
    rw [this]
  rw [unif, smul_apply, Measure.restrict_apply hmeas, hset,
    Real.volume_preimage_mul_left hc.ne', measure_preimage_add_right, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [abs_of_pos (inv_pos.2 hc), mul_inv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos two_pos]
  simp

/-- `c t + R` has the density `x ↦ P(|x - R| ≤ c) / (2 c)` if `t` is uniform and independent of
`R`. -/
theorem prod_density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R : Ω → ℝ} (hR : Measurable R) {c : ℝ} (hc : 0 < c) {A : Set ℝ} (hA : MeasurableSet A) :
    (unif.prod μ).real {p | c * p.1 + R p.2 ∈ A}
      = ∫ x in A, μ.real {ω | |x - R ω| ≤ c} / (2 * c) := by
  have hS : MeasurableSet {p : ℝ × Ω | c * p.1 + R p.2 ∈ A} := by
    have : Measurable fun p : ℝ × Ω => c * p.1 + R p.2 :=
      (measurable_fst.const_mul c).add (hR.comp measurable_snd)
    exact this hA
  have hT0 : MeasurableSet {q : ℝ × Ω | |q.1 - R q.2| ≤ c} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub (hR.comp measurable_snd)))
      measurable_const
  have hT : MeasurableSet {q : ℝ × Ω | q.1 ∈ A ∧ |q.1 - R q.2| ≤ c} :=
    (measurable_fst hA).inter hT0
  have h1 : (unif.prod μ) {p | c * p.1 + R p.2 ∈ A}
      = ENNReal.ofReal (2 * c)⁻¹ * (volume.prod μ) {q : ℝ × Ω | q.1 ∈ A ∧ |q.1 - R q.2| ≤ c} := by
    rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hT,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    exact unif_affine hc (R ω) hA
  have h2 : (volume.prod μ) {q : ℝ × Ω | q.1 ∈ A ∧ |q.1 - R q.2| ≤ c}
      = ∫⁻ x in A, μ {ω | |x - R ω| ≤ c} := by
    rw [Measure.prod_apply hT, ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      congr 1
      ext ω
      simp [hx]
    · rw [Set.indicator_of_notMem hx]
      convert measure_empty (μ := μ)
      ext ω
      simp [hx]
  have hmeasf : Measurable fun x => μ {ω | |x - R ω| ≤ c} := measurable_measure_prodMk_left hT0
  rw [measureReal_def, h1, h2, integral_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp_rw [measureReal_def]
  rw [integral_toReal hmeasf.aemeasurable (ae_of_all _ fun x => measure_lt_top _ _)]
  ring

/-- The density written with the coordinate `i`. -/
noncomputable def densAt (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (x : ℝ) : ℝ :=
  (cube m).real {u | |x - lin (others b i) u| ≤ b i} / (2 * b i)

theorem prob_densAt {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (i : Fin (m + 1)) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (cube (m + 1)).real {u | lin b u ∈ A} = ∫ x in A, densAt b i x := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unif) i
  have hS : MeasurableSet {p : ℝ × (Fin m → ℝ) | b i * p.1 + lin (others b i) p.2 ∈ A} := by
    have : Measurable fun p : ℝ × (Fin m → ℝ) => b i * p.1 + lin (others b i) p.2 :=
      (measurable_fst.const_mul _).add ((measurable_lin _).comp measurable_snd)
    exact this hA
  have h1 := hmp.measureReal_preimage hS.nullMeasurableSet
  have h2 := prod_density (cube m) (measurable_lin (others b i)) (hb i) hA
  have h3 : {u : Fin (m + 1) → ℝ | lin b u ∈ A}
      = (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) ⁻¹'
        {p : ℝ × (Fin m → ℝ) | b i * p.1 + lin (others b i) p.2 ∈ A} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have : lin b u = b i * u i + lin (others b i) fun j => u (i.succAbove j) := by
      simp [lin, others, Fin.sum_univ_succAbove _ i]
    rw [this]
    rfl
  rw [h3]
  exact h1.trans h2

theorem integrable_densAt {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (i : Fin (m + 1)) :
    Integrable (densAt b i) := by
  by_contra h
  have h1 := prob_densAt hb i MeasurableSet.univ
  simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, integral_undef h] at h1
  simp at h1

theorem integrable_dens' {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) : Integrable (dens b) :=
  integrable_densAt hb 0

/-- The law of the other coordinates has the density `dens (others b i)`. -/
theorem prob_others {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (i : Fin (m + 2)) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (cube (m + 1)).real {u | lin (others b i) u ∈ S} = ∫ s in S, dens (others b i) s :=
  prob_densAt (b := others b i) (fun _ => hb _) 0 hS

theorem setOf_abs_sub_le (b' : Fin N → ℝ) (x c : ℝ) :
    {u : Fin N → ℝ | |x - lin b' u| ≤ c} = {u | lin b' u ∈ Set.Icc (x - c) (x + c)} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem continuous_densAt {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (i : Fin (m + 2)) :
    Continuous (densAt b i) := by
  have hf : Integrable (dens (others b i)) := integrable_dens' fun j => hb _
  have hprim := intervalIntegral.continuous_primitive (μ := volume)
    (fun a c => hf.intervalIntegrable (a := a) (b := c)) 0
  have : densAt b i = fun x => ((∫ s in (0:ℝ)..(x + b i), dens (others b i) s)
      - ∫ s in (0:ℝ)..(x - b i), dens (others b i) s) / (2 * b i) := by
    funext x
    unfold densAt
    rw [setOf_abs_sub_le, prob_others hb i measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hb i]),
      intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable]
  rw [this]
  exact ((hprim.comp (continuous_id.add continuous_const)).sub
    (hprim.comp (continuous_id.sub continuous_const))).div_const _

theorem densAt_eq {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (i j : Fin (m + 2)) :
    densAt b i = densAt b j := by
  have hae : densAt b i =ᵐ[volume] densAt b j :=
    Integrable.ae_eq_of_forall_setIntegral_eq _ _ (integrable_densAt hb i) (integrable_densAt hb j)
      fun s hs _ => by rw [← prob_densAt hb i hs, ← prob_densAt hb j hs]
  exact ((continuous_densAt hb i).ae_eq_iff_eq volume (continuous_densAt hb j)).1 hae

/-- The indicator of `[-c, c]`. -/
noncomputable def ker (c z : ℝ) : ℝ := if |z| ≤ c then 1 else 0

theorem ker_nonneg (c z : ℝ) : 0 ≤ ker c z := by
  unfold ker
  split_ifs <;> norm_num

theorem ker_norm_le (c z : ℝ) : ‖ker c z‖ ≤ 1 := by
  unfold ker
  split_ifs <;> norm_num

theorem measurable_ker (c : ℝ) : Measurable (ker c) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
    measurable_const

theorem ker_tp2 (c : ℝ) (w₁ w₂ y₁ y₂ : ℝ) (hw : w₁ ≤ w₂) (hy : y₁ ≤ y₂) :
    ker c (w₁ - y₂) * ker c (w₂ - y₁) ≤ ker c (w₁ - y₁) * ker c (w₂ - y₂) := by
  by_cases h : |w₁ - y₂| ≤ c ∧ |w₂ - y₁| ≤ c
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 h2
    have h3 : |w₁ - y₁| ≤ c := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 : |w₂ - y₂| ≤ c := abs_le.2 ⟨by linarith, by linarith⟩
    simp [ker, h1, h2, h3, h4]
  · have : ker c (w₁ - y₂) * ker c (w₂ - y₁) = 0 := by
      rw [not_and_or] at h
      rcases h with h | h <;> simp [ker, h]
    rw [this]
    exact mul_nonneg (ker_nonneg _ _) (ker_nonneg _ _)

/-- The basic composition formula: a convolution of totally positive kernels of order two is
totally positive of order two. -/
theorem tp2_comp {f k : ℝ → ℝ} (hf : Integrable f) (hk : Measurable k) {C : ℝ}
    (hkC : ∀ z, ‖k z‖ ≤ C)
    (hfT : ∀ x₁ x₂ w₁ w₂ : ℝ, x₁ ≤ x₂ → w₁ ≤ w₂ →
      f (x₁ - w₂) * f (x₂ - w₁) ≤ f (x₁ - w₁) * f (x₂ - w₂))
    (hkT : ∀ w₁ w₂ y₁ y₂ : ℝ, w₁ ≤ w₂ → y₁ ≤ y₂ →
      k (w₁ - y₂) * k (w₂ - y₁) ≤ k (w₁ - y₁) * k (w₂ - y₂))
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    (∫ w, f (x₁ - w) * k (w - y₂)) * (∫ w, f (x₂ - w) * k (w - y₁))
      ≤ (∫ w, f (x₁ - w) * k (w - y₁)) * (∫ w, f (x₂ - w) * k (w - y₂)) := by
  set a : ℝ → ℝ → ℝ → ℝ := fun x y w => f (x - w) * k (w - y) with ha
  have hint : ∀ x y, Integrable (a x y) := fun x y =>
    (hf.comp_sub_left x).mul_bdd (hk.comp (measurable_id.sub_const y)).aestronglyMeasurable
      (ae_of_all _ fun w => hkC _)
  have hp : ∀ x y x' y', Integrable (fun z : ℝ × ℝ => a x y z.1 * a x' y' z.2)
      (volume.prod volume) := fun x y x' y' => (hint x y).mul_prod (hint x' y')
  have e : ∀ x y x' y', (∫ w, a x y w) * (∫ w, a x' y' w)
      = ∫ z : ℝ × ℝ, a x y z.1 * a x' y' z.2 ∂(volume.prod volume) := fun x y x' y' =>
    (integral_prod_mul (a x y) (a x' y')).symm
  have key : 0 ≤ ∫ z : ℝ × ℝ, (a x₁ y₁ z.1 * a x₂ y₂ z.2 + a x₂ y₂ z.1 * a x₁ y₁ z.2
      - a x₁ y₂ z.1 * a x₂ y₁ z.2 - a x₂ y₁ z.1 * a x₁ y₂ z.2) ∂(volume.prod volume) := by
    refine integral_nonneg fun z => ?_
    obtain ⟨w₁, w₂⟩ := z
    have hfac : a x₁ y₁ w₁ * a x₂ y₂ w₂ + a x₂ y₂ w₁ * a x₁ y₁ w₂
        - a x₁ y₂ w₁ * a x₂ y₁ w₂ - a x₂ y₁ w₁ * a x₁ y₂ w₂
        = (f (x₁ - w₁) * f (x₂ - w₂) - f (x₁ - w₂) * f (x₂ - w₁))
          * (k (w₁ - y₁) * k (w₂ - y₂) - k (w₁ - y₂) * k (w₂ - y₁)) := by
      simp only [ha]
      ring
    show 0 ≤ a x₁ y₁ w₁ * a x₂ y₂ w₂ + a x₂ y₂ w₁ * a x₁ y₁ w₂
        - a x₁ y₂ w₁ * a x₂ y₁ w₂ - a x₂ y₁ w₁ * a x₁ y₂ w₂
    rw [hfac]
    rcases le_total w₁ w₂ with h | h
    · exact mul_nonneg (sub_nonneg.2 (hfT _ _ _ _ hx h)) (sub_nonneg.2 (hkT _ _ _ _ h hy))
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hfT _ _ _ _ hx h)) (sub_nonpos.2 ?_)
      have := hkT _ _ _ _ h hy
      linarith [mul_comm (k (w₂ - y₂)) (k (w₁ - y₁)), mul_comm (k (w₂ - y₁)) (k (w₁ - y₂))]
  have s1 : ∫ z : ℝ × ℝ, (a x₁ y₁ z.1 * a x₂ y₂ z.2 + a x₂ y₂ z.1 * a x₁ y₁ z.2
      - a x₁ y₂ z.1 * a x₂ y₁ z.2 - a x₂ y₁ z.1 * a x₁ y₂ z.2) ∂(volume.prod volume)
      = (∫ z : ℝ × ℝ, (a x₁ y₁ z.1 * a x₂ y₂ z.2 + a x₂ y₂ z.1 * a x₁ y₁ z.2
        - a x₁ y₂ z.1 * a x₂ y₁ z.2) ∂(volume.prod volume))
        - ∫ z : ℝ × ℝ, a x₂ y₁ z.1 * a x₁ y₂ z.2 ∂(volume.prod volume) :=
    integral_sub (((hp x₁ y₁ x₂ y₂).add (hp x₂ y₂ x₁ y₁)).sub (hp x₁ y₂ x₂ y₁)) (hp x₂ y₁ x₁ y₂)
  have s2 : ∫ z : ℝ × ℝ, (a x₁ y₁ z.1 * a x₂ y₂ z.2 + a x₂ y₂ z.1 * a x₁ y₁ z.2
        - a x₁ y₂ z.1 * a x₂ y₁ z.2) ∂(volume.prod volume)
      = (∫ z : ℝ × ℝ, (a x₁ y₁ z.1 * a x₂ y₂ z.2 + a x₂ y₂ z.1 * a x₁ y₁ z.2)
        ∂(volume.prod volume))
        - ∫ z : ℝ × ℝ, a x₁ y₂ z.1 * a x₂ y₁ z.2 ∂(volume.prod volume) :=
    integral_sub ((hp x₁ y₁ x₂ y₂).add (hp x₂ y₂ x₁ y₁)) (hp x₁ y₂ x₂ y₁)
  have s3 : ∫ z : ℝ × ℝ, (a x₁ y₁ z.1 * a x₂ y₂ z.2 + a x₂ y₂ z.1 * a x₁ y₁ z.2)
        ∂(volume.prod volume)
      = (∫ z : ℝ × ℝ, a x₁ y₁ z.1 * a x₂ y₂ z.2 ∂(volume.prod volume))
        + ∫ z : ℝ × ℝ, a x₂ y₂ z.1 * a x₁ y₁ z.2 ∂(volume.prod volume) :=
    integral_add (hp x₁ y₁ x₂ y₂) (hp x₂ y₂ x₁ y₁)
  rw [s1, s2, s3, ← e, ← e, ← e, ← e] at key
  show (∫ w, a x₁ y₂ w) * (∫ w, a x₂ y₁ w) ≤ (∫ w, a x₁ y₁ w) * (∫ w, a x₂ y₂ w)
  linarith [mul_comm (∫ w, a x₁ y₁ w) (∫ w, a x₂ y₂ w), mul_comm (∫ w, a x₁ y₂ w) (∫ w, a x₂ y₁ w)]

theorem dens_fin_one (b : Fin 1 → ℝ) (x : ℝ) : dens b x = ker (b 0) x / (2 * b 0) := by
  unfold dens ker
  by_cases h : |x| ≤ b 0 <;> simp [lin, h]

/-- The recursion for the density. -/
theorem dens_succ_sub {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (x y : ℝ) :
    dens b (x - y) = (∫ w, dens (others b 0) (x - w) * ker (b 0) (w - y)) / (2 * b 0) := by
  have hS : MeasurableSet {s : ℝ | |x - y - s| ≤ b 0} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub measurable_id))
      measurable_const
  have h1 : (cube (m + 1)).real {u | |x - y - lin (others b 0) u| ≤ b 0}
      = ∫ s in {s : ℝ | |x - y - s| ≤ b 0}, dens (others b 0) s := prob_others hb 0 hS
  have h2 : ∫ s in {s : ℝ | |x - y - s| ≤ b 0}, dens (others b 0) s
      = ∫ s, dens (others b 0) s * ker (b 0) (x - y - s) := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases h : |x - y - s| ≤ b 0 <;> simp [Set.indicator, ker, h]
  have h3 := integral_sub_left_eq_self
    (fun s => dens (others b 0) s * ker (b 0) (x - y - s)) volume x
  simp only [sub_sub_sub_cancel_left] at h3
  rw [show dens b (x - y)
      = (cube (m + 1)).real {u | |x - y - lin (others b 0) u| ≤ b 0} / (2 * b 0) from rfl,
    h1, h2, ← h3]

theorem dens_tp2 : ∀ (m : ℕ) (b : Fin (m + 1) → ℝ), (∀ j, 0 < b j) → ∀ x₁ x₂ y₁ y₂ : ℝ,
    x₁ ≤ x₂ → y₁ ≤ y₂ →
    dens b (x₁ - y₂) * dens b (x₂ - y₁) ≤ dens b (x₁ - y₁) * dens b (x₂ - y₂)
  | 0, b, hb, x₁, x₂, y₁, y₂, hx, hy => by
    have h0 := hb 0
    have key := ker_tp2 (b 0) _ _ _ _ hx hy
    simp only [dens_fin_one]
    rw [div_mul_div_comm, div_mul_div_comm]
    gcongr
  | m + 1, b, hb, x₁, x₂, y₁, y₂, hx, hy => by
    have h0 := hb 0
    have hpos : ∀ j, 0 < others b 0 j := fun j => hb _
    have key := tp2_comp (integrable_dens' hpos) (measurable_ker (b 0)) (ker_norm_le (b 0))
      (dens_tp2 m (others b 0) hpos) (ker_tp2 (b 0)) hx hy
    rw [dens_succ_sub hb, dens_succ_sub hb, dens_succ_sub hb, dens_succ_sub hb,
      div_mul_div_comm, div_mul_div_comm]
    gcongr

end Shepp.Density

namespace Shepp

variable {m N : ℕ}

variable {b : Fin (m + 1) → ℝ}

theorem dens_nonneg (hb : ∀ j, 0 < b j) (x : ℝ) : 0 ≤ dens b x := by
  have h0 := hb 0
  exact div_nonneg measureReal_nonneg (by positivity)

/-- `dens` may be computed with any coordinate. -/
theorem dens_eq (hm : 1 ≤ m) (hb : ∀ j, 0 < b j) (i : Fin (m + 1)) (x : ℝ) :
    dens b x = (cube m).real {u | |x - lin (others b i) u| ≤ b i} / (2 * b i) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact congrFun (Density.densAt_eq hb 0 i) x

/-- `dens b` is the density of `∑ b j * u j`. -/
theorem prob_eq_integral_dens (hb : ∀ j, 0 < b j) {A : Set ℝ} (hA : MeasurableSet A) :
    (cube (m + 1)).real {u | lin b u ∈ A} = ∫ x in A, dens b x :=
  Density.prob_densAt hb 0 hA

theorem integrable_dens (hb : ∀ j, 0 < b j) : Integrable (dens b) :=
  Density.integrable_dens' hb

theorem continuous_dens (hm : 1 ≤ m) (hb : ∀ j, 0 < b j) : Continuous (dens b) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact Density.continuous_densAt hb 0

theorem dens_neg (_hb : ∀ j, 0 < b j) (x : ℝ) : dens b (-x) = dens b x := by
  unfold dens
  congr 1
  rw [← Density.cube_real_neg m (S := {u | |x - lin (others b 0) u| ≤ b 0})
    (measurableSet_le (continuous_abs.measurable.comp
      (measurable_const.sub (Density.measurable_lin _))) measurable_const)]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, Density.lin_neg]
  have : -x - lin (others b 0) u = -(x - -lin (others b 0) u) := by ring
  rw [this, abs_neg]

/-- Log-concavity, without division. -/
theorem dens_mul_le (hb : ∀ j, 0 < b j) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    dens b (x₁ - y₂) * dens b (x₂ - y₁) ≤ dens b (x₁ - y₁) * dens b (x₂ - y₂) :=
  Density.dens_tp2 m b hb _ _ _ _ hx hy

theorem dens_antitone (hb : ∀ j, 0 < b j) : AntitoneOn (dens b) (Set.Ici 0) := by
  intro y hy x hx hyx
  rw [Set.mem_Ici] at hy hx
  have h := dens_mul_le hb (x₁ := 0) (x₂ := x - y) (y₁ := -y) (y₂ := x) (by linarith)
    (by linarith)
  have e1 : (0 : ℝ) - x = -x := by ring
  have e2 : x - y - -y = x := by ring
  have e3 : (0 : ℝ) - -y = y := by ring
  have e4 : x - y - x = -y := by ring
  rw [e1, e2, e3, e4, dens_neg hb, dens_neg hb] at h
  exact (mul_self_le_mul_self_iff (dens_nonneg hb x) (dens_nonneg hb y)).2 h

/-- The tail decreases at least as fast as the density. -/
theorem tail_mul_le (hb : ∀ j, 0 < b j) {x : ℝ} (hx : 0 ≤ x) :
    (cube (m + 1)).real {u | x < lin b u} * dens b 0 ≤ dens b x / 2 := by
  have hf := integrable_dens hb
  have hml := Density.measurable_lin b
  have hsym : (cube (m + 1)).real {u | 0 < lin b u} ≤ 1 / 2 := by
    have hneg : (cube (m + 1)).real {u | lin b u < 0} = (cube (m + 1)).real {u | 0 < lin b u} := by
      rw [← Density.cube_real_neg (m + 1) (S := {u | 0 < lin b u})
        (measurableSet_lt measurable_const hml)]
      congr 1
      ext u
      simp [Density.lin_neg]
    have hdisj : Disjoint {u | 0 < lin b u} {u | lin b u < 0} :=
      Set.disjoint_left.2 fun u (h1 : 0 < lin b u) (h2 : lin b u < 0) => lt_asymm h1 h2
    have hun := measureReal_union (μ := cube (m + 1)) hdisj
      (measurableSet_lt hml measurable_const)
    have hle : (cube (m + 1)).real ({u | 0 < lin b u} ∪ {u | lin b u < 0}) ≤ 1 :=
      measureReal_le_one
    linarith
  have hset : ∀ y : ℝ, {u : Fin (m + 1) → ℝ | y < lin b u} = {u | lin b u ∈ Set.Ioi y} :=
    fun y => by ext u; simp
  have h1 : (cube (m + 1)).real {u | x < lin b u} = ∫ s in Set.Ioi x, dens b s := by
    rw [hset]
    exact prob_eq_integral_dens hb measurableSet_Ioi
  have h0 : (cube (m + 1)).real {u | 0 < lin b u} = ∫ s in Set.Ioi 0, dens b s := by
    rw [hset]
    exact prob_eq_integral_dens hb measurableSet_Ioi
  have h2 : ∫ s in Set.Ioi x, dens b (s - x) = (cube (m + 1)).real {u | 0 < lin b u} := by
    rw [h0, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_right_eq_self (μ := volume) ((Set.Ioi (0 : ℝ)).indicator (dens b)) x]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp [Set.indicator]
  calc (cube (m + 1)).real {u | x < lin b u} * dens b 0
      = ∫ s in Set.Ioi x, dens b s * dens b 0 := by rw [h1, integral_mul_const]
    _ ≤ ∫ s in Set.Ioi x, dens b x * dens b (s - x) := by
        refine setIntegral_mono_on (hf.mul_const _).integrableOn
          ((hf.comp_sub_right x).const_mul _).integrableOn measurableSet_Ioi fun s hs => ?_
        rw [Set.mem_Ioi] at hs
        have h := dens_mul_le hb (x₁ := 0) (x₂ := s - x) (y₁ := -x) (y₂ := 0) (by linarith)
          (by linarith)
        have e1 : (0 : ℝ) - 0 = 0 := by ring
        have e2 : s - x - -x = s := by ring
        have e3 : (0 : ℝ) - -x = x := by ring
        have e4 : s - x - 0 = s - x := by ring
        rw [e1, e2, e3, e4] at h
        linarith [mul_comm (dens b 0) (dens b s)]
    _ = dens b x * (cube (m + 1)).real {u | 0 < lin b u} := by rw [integral_const_mul, h2]
    _ ≤ dens b x / 2 := by nlinarith [dens_nonneg hb x]

end Shepp
