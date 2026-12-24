import Shepp.Ceiling.Basic
import Shepp.Ceiling.Density
import Shepp.Ceiling.Slice
import Shepp.Ceiling.DensityBound

/-! # The key inequality `E |S| f(S) ≤ 1/4` -/

open MeasureTheory Finset

namespace Shepp.Key

variable {m N : ℕ}

/-! ### Linear forms, the cube, means over signs -/

theorem measurable_lin (c : Fin N → ℝ) : Measurable (lin c) := by
  unfold lin
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _

theorem lin_neg (c u : Fin N → ℝ) : lin c (-u) = -lin c u := by
  simp [lin, Finset.sum_neg_distrib]

theorem lin_sub (c x y : Fin N → ℝ) : lin c (fun j => x j - y j) = lin c x - lin c y := by
  unfold lin
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem lin_cons {k : ℕ} (b x : Fin (k + 1) → ℝ) :
    lin b x = b 0 * x 0 + lin (others b 0) fun j => x j.succ := by
  simp [lin, others, Fin.sum_univ_succ]

theorem lin_insertNth {k : ℕ} (b : Fin (k + 1) → ℝ) (j : Fin (k + 1)) (t : ℝ) (w : Fin k → ℝ) :
    lin b (j.insertNth t w) = b j * t + lin (others b j) w := by
  simp only [lin, others]
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem measurable_insertNth {α : Type*} [MeasurableSpace α] {k : ℕ} (i : Fin (k + 1))
    {f : α → ℝ} {p : α → Fin k → ℝ} (hf : Measurable f) (hp : Measurable p) :
    Measurable fun x => (i.insertNth (f x) (p x) : Fin (k + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp (hf.prodMk hp)

theorem ae_cube (k : ℕ) : ∀ᵐ u ∂(cube k), ∀ l, |u l| ≤ 1 := by
  refine ae_all_iff.2 fun l => ?_
  have h1 : ∀ᵐ x ∂unif, |x| ≤ 1 := by
    refine Measure.ae_smul_measure ?_ _
    exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => abs_le.2 hx
  exact (measurePreserving_eval (fun _ : Fin k => unif) l).quasiMeasurePreserving.ae h1

theorem ae_cube_ne (k : ℕ) (x : ℝ) : ∀ᵐ u ∂(cube k), ∀ l, u l ≠ x := by
  refine ae_all_iff.2 fun l => ?_
  have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)
  have h1 : ∀ᵐ t ∂unif, t ≠ x := unif_absolutelyContinuous.ae_le h0
  exact (measurePreserving_eval (fun _ : Fin k => unif) l).quasiMeasurePreserving.ae h1

theorem avgSign_mono {F G : (Fin N → ℝ) → ℝ} (h : ∀ x, F x ≤ G x) : avgSign F ≤ avgSign G := by
  unfold avgSign
  exact (div_le_div_iff_of_pos_right (by positivity)).2 (Finset.sum_le_sum fun e _ => h _)

theorem avgSign_add_mul (c d : ℝ) (F G : (Fin N → ℝ) → ℝ) :
    avgSign (fun x => c * F x + d * G x) = c * avgSign F + d * avgSign G := by
  unfold avgSign
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem avgSign_const_mul (c : ℝ) (F : (Fin N → ℝ) → ℝ) :
    avgSign (fun x => c * F x) = c * avgSign F := by
  unfold avgSign
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avgSign_const (c : ℝ) : avgSign (fun _ : Fin N → ℝ => c) = c := by
  unfold avgSign
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp

theorem sg_true : sg true = 1 := by simp [sg]

theorem sg_false : sg false = -1 := by simp [sg]

theorem sg_dec (p : Prop) [Decidable p] : sg (decide p) = if p then 1 else -1 := by
  by_cases h : p <;> simp [sg, h]

theorem bool_eq_decide {x : Bool} {p : Prop} [Decidable p] (h : x = true ↔ p) : x = decide p := by
  cases x <;> simp_all

/-! ### The law of a linear form -/

theorem map_lin {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ j, 0 < c j) :
    (cube (n + 1)).map (lin c) = volume.withDensity fun x => ENNReal.ofReal (dens c x) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (measurable_lin c) hs, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_dens hc).integrableOn
      (ae_of_all _ fun x => dens_nonneg hc x),
    ← prob_eq_integral_dens hc hs, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

theorem integral_lin {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ j, 0 < c j) {F : ℝ → ℝ}
    (hF : Measurable F) :
    ∫ u, F (lin c u) ∂(cube (n + 1)) = ∫ x, dens c x * F x := by
  have hd : AEMeasurable (fun x => ENNReal.ofReal (dens c x)) volume :=
    (integrable_dens hc).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [← integral_map (measurable_lin c).aemeasurable hF.aestronglyMeasurable, map_lin hc,
    integral_withDensity_eq_integral_toReal_smul₀ hd (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (ENNReal.ofReal (dens c x)).toReal • F x = dens c x * F x
  rw [ENNReal.toReal_ofReal (dens_nonneg hc x), smul_eq_mul]

theorem prob_abs {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ j, 0 < c j) (r : ℝ) :
    (cube (n + 1)).real {u | |lin c u| ≤ r} = ∫ x in Set.Icc (-r) r, dens c x := by
  have : {u : Fin (n + 1) → ℝ | |lin c u| ≤ r} = {u | lin c u ∈ Set.Icc (-r) r} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  rw [this]
  exact prob_eq_integral_dens hc measurableSet_Icc

theorem null_lin_eq {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ j, 0 < c j) (x : ℝ) :
    ∀ᵐ u ∂(cube (n + 1)), lin c u ≠ x := by
  have h := prob_eq_integral_dens hc (measurableSet_singleton x)
  rw [Measure.restrict_eq_zero.2 (measure_singleton x), integral_zero_measure] at h
  have h0 : (cube (n + 1)) {u | lin c u ∈ ({x} : Set ℝ)} = 0 := (measureReal_eq_zero_iff).1 h
  exact measure_eq_zero_iff_ae_notMem.1 h0

/-! ### Symmetric unimodal densities on the line -/

/-- A symmetric, unimodal, log-concave probability density. -/
structure SU (q : ℝ → ℝ) : Prop where
  int : Integrable q
  nonneg : ∀ x, 0 ≤ q x
  even : ∀ x, q (-x) = q x
  anti : AntitoneOn q (Set.Ici 0)
  mass : ∫ x, q x = 1
  tp : ∀ x₁ x₂ y₁ y₂ : ℝ, x₁ ≤ x₂ → y₁ ≤ y₂ →
    q (x₁ - y₂) * q (x₂ - y₁) ≤ q (x₁ - y₁) * q (x₂ - y₂)

theorem su_dens {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ j, 0 < c j) : SU (dens c) where
  int := integrable_dens hc
  nonneg := dens_nonneg hc
  even := dens_neg hc
  anti := dens_antitone hc
  mass := by
    have h := prob_eq_integral_dens hc MeasurableSet.univ
    simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ] at h
    rw [← h]
    simp
  tp := fun _ _ _ _ hx hy => dens_mul_le hc hx hy

theorem SU.abs {q : ℝ → ℝ} (h : SU q) (x : ℝ) : q |x| = q x := by
  rcases abs_choice x with hx | hx <;> rw [hx]
  exact h.even x

theorem SU.le_of_abs_le {q : ℝ → ℝ} (h : SU q) {x y : ℝ} (hxy : |x| ≤ |y|) : q y ≤ q x := by
  rw [← h.abs x, ← h.abs y]
  exact h.anti (Set.mem_Ici.2 (abs_nonneg x)) (Set.mem_Ici.2 (abs_nonneg y)) hxy

/-- Log-concavity for four points with the same sum of the outer and the inner pair. -/
theorem SU.four {q : ℝ → ℝ} (h : SU q) {A B C D : ℝ} (h1 : A ≤ B) (h2 : A ≤ C)
    (h3 : A + D = B + C) : q A * q D ≤ q B * q C := by
  have := h.tp B D 0 (B - A) (by linarith) (by linarith)
  rwa [show B - (B - A) = A by ring, show D - 0 = D by ring, show B - 0 = B by ring,
    show D - (B - A) = C by linarith] at this

/-- The mass of `[-t, t]` is concave in `t`. -/
theorem SU.conc {q : ℝ → ℝ} (h : SU q) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    s * ∫ x in Set.Icc (-t) t, q x ≤ t * ∫ x in Set.Icc (-s) s, q x := by
  have ht : 0 ≤ t := hs.trans hst
  have hi : ∀ r : ℝ, IntegrableOn (fun x => q x - q s) (Set.Icc (-r) r) := fun r =>
    Integrable.sub h.int.integrableOn continuous_const.integrableOn_Icc
  have e : ∀ r : ℝ, 0 ≤ r →
      ∫ x in Set.Icc (-r) r, (q x - q s) = (∫ x in Set.Icc (-r) r, q x) - 2 * r * q s := by
    intro r hr
    rw [integral_sub h.int.integrableOn continuous_const.integrableOn_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have h1 : 0 ≤ ∫ x in Set.Icc (-s) s, (q x - q s) :=
    setIntegral_nonneg measurableSet_Icc fun x hx => sub_nonneg.2 (h.le_of_abs_le (by
      rw [abs_of_nonneg hs]
      exact abs_le.2 hx))
  have h2 : ∫ x in Set.Icc (-t) t, (q x - q s) ≤ ∫ x in Set.Icc (-s) s, (q x - q s) := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_mono ((hi t).integrable_indicator measurableSet_Icc)
      ((hi s).integrable_indicator measurableSet_Icc) fun x => ?_
    by_cases hx : x ∈ Set.Icc (-s) s
    · have hx' : x ∈ Set.Icc (-t) t := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      exact le_refl _
    · by_cases hx' : x ∈ Set.Icc (-t) t
      · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem hx']
        have hsx : s < |x| := not_le.1 fun hh => hx (abs_le.1 hh)
        exact sub_nonpos.2 (h.le_of_abs_le (by rw [abs_of_nonneg hs]; exact hsx.le))
      · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
        exact le_refl _
  rw [e s hs] at h1
  rw [e s hs, e t ht] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 hs, mul_nonneg (sub_nonneg.2 hst) h1]

/-- The tail of a symmetric density. -/
theorem SU.tail {q : ℝ → ℝ} (h : SU q) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in Set.Ioi s, q x = (1 - ∫ x in Set.Icc (-s) s, q x) / 2 := by
  have h1 : ∫ x in Set.Iic (-s), q x = ∫ x in Set.Ioi s, q x := by
    rw [← integral_comp_neg_Ioi]
    simp only [h.even]
  have h2 := integral_add_compl (measurableSet_Iic (a := -s)) h.int
  have hdis : Disjoint (Set.Ioc (-s) s) (Set.Ioi s) :=
    Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx.2 hx'
  rw [Set.compl_Iic, ← Set.Ioc_union_Ioi_eq_Ioi (show -s ≤ s by linarith),
    setIntegral_union hdis measurableSet_Ioi h.int.integrableOn h.int.integrableOn,
    ← integral_Icc_eq_integral_Ioc, h.mass, h1] at h2
  linarith

/-- The mass of a window of half-width `a` around `x`. -/
noncomputable def win (q : ℝ → ℝ) (a x : ℝ) : ℝ := ∫ y in (x - a)..(x + a), q y

theorem SU.win_right {q : ℝ → ℝ} (h : SU q) {a : ℝ} (ha : 0 ≤ a) {x x' : ℝ} (hx : x ≤ x') :
    win q a x * q (x' + a) ≤ q (x + a) * win q a x' := by
  have hw : win q a x' = ∫ y in (x - a)..(x + a), q (y + (x' - x)) := by
    rw [win, intervalIntegral.integral_comp_add_right q (x' - x),
      show x - a + (x' - x) = x' - a by ring, show x + a + (x' - x) = x' + a by ring]
  have key : ∫ y in (x - a)..(x + a), q y * q (x' + a)
      ≤ ∫ y in (x - a)..(x + a), q (x + a) * q (y + (x' - x)) := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun y hy => ?_
    · exact h.int.intervalIntegrable.mul_const _
    · exact (h.int.comp_add_right _).intervalIntegrable.const_mul _
    · exact h.four hy.2 (by linarith) (by ring)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, ← hw] at key
  exact key

theorem SU.win_left {q : ℝ → ℝ} (h : SU q) {a : ℝ} (ha : 0 ≤ a) {x x' : ℝ} (hx : x ≤ x') :
    q (x - a) * win q a x' ≤ win q a x * q (x' - a) := by
  have hw : win q a x' = ∫ y in (x - a)..(x + a), q (y + (x' - x)) := by
    rw [win, intervalIntegral.integral_comp_add_right q (x' - x),
      show x - a + (x' - x) = x' - a by ring, show x + a + (x' - x) = x' + a by ring]
  have key : ∫ y in (x - a)..(x + a), q (x - a) * q (y + (x' - x))
      ≤ ∫ y in (x - a)..(x + a), q y * q (x' - a) := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun y hy => ?_
    · exact (h.int.comp_add_right _).intervalIntegrable.const_mul _
    · exact h.int.intervalIntegrable.mul_const _
    · exact h.four hy.1 (by linarith) (by ring)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, ← hw] at key
  exact key

theorem SU.win_sub {q : ℝ → ℝ} (h : SU q) (a x δ : ℝ) :
    win q a (x + δ) - win q a x = ∫ τ in (0 : ℝ)..δ, (q (τ + (x + a)) - q (τ + (x - a))) := by
  have hi : ∀ u v : ℝ, IntervalIntegrable q volume u v := fun u v => h.int.intervalIntegrable
  rw [intervalIntegral.integral_sub (h.int.comp_add_right _).intervalIntegrable
      (h.int.comp_add_right _).intervalIntegrable,
    intervalIntegral.integral_comp_add_right q (x + a),
    intervalIntegral.integral_comp_add_right q (x - a), zero_add, zero_add]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi (x - a) (x + a))
    (hi (x + a) (δ + (x + a)))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hi (x - a) (δ + (x - a)))
    (hi (δ + (x - a)) (δ + (x + a)))
  unfold win
  rw [show x + δ - a = δ + (x - a) by ring, show x + δ + a = δ + (x + a) by ring]
  linarith

/-- The tangent bound to the right of `x`. -/
theorem SU.tangent_right {q : ℝ → ℝ} (h : SU q) {a : ℝ} (ha : 0 ≤ a)
    (hanti : AntitoneOn (win q a) (Set.Ici 0)) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hD : q (x + a) ≤ q (x - a)) :
    win q a x * (win q a (x + t) - win q a x)
      ≤ -((q (x - a) - q (x + a)) * t * win q a (x + t)) := by
  rw [h.win_sub, ← intervalIntegral.integral_const_mul]
  have key : ∫ τ in (0 : ℝ)..t, win q a x * (q (τ + (x + a)) - q (τ + (x - a)))
      ≤ ∫ τ in (0 : ℝ)..t, -((q (x - a) - q (x + a)) * win q a (x + t)) := by
    refine intervalIntegral.integral_mono_on ht ?_ ?_ fun τ hτ => ?_
    · exact (((h.int.comp_add_right _).sub (h.int.comp_add_right _)).intervalIntegrable).const_mul _
    · exact intervalIntegrable_const
    · have hxτ : x ≤ x + τ := by linarith [hτ.1]
      have r1 := h.win_right ha hxτ
      have r2 := h.win_left ha hxτ
      have r3 : win q a (x + t) ≤ win q a (x + τ) :=
        hanti (Set.mem_Ici.2 (by linarith [hτ.1])) (Set.mem_Ici.2 (by linarith))
          (by linarith [hτ.2])
      rw [show τ + (x + a) = x + τ + a by ring, show τ + (x - a) = x + τ - a by ring]
      nlinarith [mul_le_mul_of_nonneg_left r3 (sub_nonneg.2 hD)]
  refine key.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The tangent bound to the left of `β`. -/
theorem SU.tangent_left {q : ℝ → ℝ} (h : SU q) {a : ℝ} (ha : 0 ≤ a)
    (hanti : AntitoneOn (win q a) (Set.Ici 0)) {β t : ℝ} (ht : 0 ≤ t) (htβ : t ≤ β)
    (hD : q (β + a) ≤ q (β - a)) :
    -((q (β - a) - q (β + a)) * t * win q a (β - t))
      ≤ win q a β * (win q a β - win q a (β - t)) := by
  have e := h.win_sub a (β - t) t
  rw [show β - t + t = β by ring] at e
  rw [e, ← intervalIntegral.integral_const_mul]
  have key : ∫ τ in (0 : ℝ)..t, -((q (β - a) - q (β + a)) * win q a (β - t))
      ≤ ∫ τ in (0 : ℝ)..t, win q a β * (q (τ + (β - t + a)) - q (τ + (β - t - a))) := by
    refine intervalIntegral.integral_mono_on ht ?_ ?_ fun τ hτ => ?_
    · exact intervalIntegrable_const
    · exact (((h.int.comp_add_right _).sub (h.int.comp_add_right _)).intervalIntegrable).const_mul _
    · have hxτ : β - t + τ ≤ β := by linarith [hτ.2]
      have r1 := h.win_right ha hxτ
      have r2 := h.win_left ha hxτ
      have r3 : win q a (β - t + τ) ≤ win q a (β - t) :=
        hanti (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith [hτ.1]))
          (by linarith [hτ.1])
      rw [show τ + (β - t + a) = β - t + τ + a by ring,
        show τ + (β - t - a) = β - t + τ - a by ring]
      nlinarith [mul_le_mul_of_nonneg_left r3 (sub_nonneg.2 hD)]
  refine le_trans (le_of_eq ?_) key
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The one-dimensional content of the first case: at `β = a / p` the window has at most half the
mass of the central one, and there is a tangent bound there. -/
theorem SU.case_one {q : ℝ → ℝ} (h : SU q) {a : ℝ} (ha : 0 < a)
    (hanti : AntitoneOn (win q a) (Set.Ici 0)) (hp : 1 / 2 ≤ win q a 0) (hp1 : win q a 0 ≤ 1) :
    ∃ β D : ℝ, 0 < β ∧ 0 ≤ D ∧ β * win q a 0 = a ∧ win q a β ≤ win q a 0 / 2 ∧
      ∀ s, 0 ≤ s → win q a s * (win q a β + D * (s - β)) ≤ win q a β * win q a β := by
  have hpF : win q a 0 = ∫ x in Set.Icc (-a) a, q x := by
    rw [win, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc,
      zero_sub, zero_add]
  obtain ⟨p, hpdef⟩ : ∃ p, p = win q a 0 := ⟨_, rfl⟩
  rw [← hpdef] at hp hp1 hpF ⊢
  have hp0 : 0 < p := by linarith
  obtain ⟨β, hβdef⟩ : ∃ β, β = a / p := ⟨_, rfl⟩
  have hβp : β * p = a := by rw [hβdef]; exact div_mul_cancel₀ a hp0.ne'
  have hβ0 : 0 < β := by rw [hβdef]; exact div_pos ha hp0
  have hs0 : 0 ≤ β - a := by nlinarith [mul_le_mul_of_nonneg_left hp1 hβ0.le]
  have hs1 : β - a ≤ a := by nlinarith [mul_le_mul_of_nonneg_left hp hβ0.le]
  have hconc := h.conc hs0 hs1
  rw [← hpF] at hconc
  have hwβ : win q a β ≤ p / 2 := by
    have e1 : win q a β = ∫ x in Set.Ioc (β - a) (β + a), q x := by
      rw [win, intervalIntegral.integral_of_le (by linarith)]
    have e2 : ∫ x in Set.Ioc (β - a) (β + a), q x ≤ ∫ x in Set.Ioi (β - a), q x :=
      setIntegral_mono_set h.int.integrableOn (ae_of_all _ h.nonneg)
        (Filter.Eventually.of_forall fun x hx => hx.1)
    have e3 := h.tail hs0
    have e4 : (β - a) * p = a - a * p := by rw [sub_mul, hβp]
    have e5 : 1 - p ≤ ∫ x in Set.Icc (-(β - a)) (β - a), q x := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_left hcon ha]
    rw [e1]
    linarith
  have hD : q (β + a) ≤ q (β - a) :=
    h.le_of_abs_le (by rw [abs_of_nonneg hs0, abs_of_nonneg (by linarith)]; linarith)
  refine ⟨β, q (β - a) - q (β + a), hβ0, sub_nonneg.2 hD, hβp, hwβ, fun s hs => ?_⟩
  rcases le_total β s with hβs | hβs
  · have := h.tangent_right ha.le hanti hβ0.le (sub_nonneg.2 hβs) hD
    rw [show β + (s - β) = s by ring] at this
    nlinarith
  · have := h.tangent_left ha.le hanti (sub_nonneg.2 hβs) (show β - s ≤ β by linarith) hD
    rw [show β - (β - s) = s by ring] at this
    nlinarith

/-- The averaging step of the first case. -/
theorem avg_tangent {W : ℝ → ℝ} {X : (Fin N → ℝ) → ℝ} (hX : ∀ x, 0 ≤ X x) (hW : ∀ s, 0 ≤ W s)
    (hanti : AntitoneOn W (Set.Ici 0)) {β D a : ℝ} (hD : 0 ≤ D) (hp : 0 < W 0) (hβ : 0 ≤ β)
    (hβp : β * W 0 = a) (hWβ : W β ≤ W 0 / 2)
    (hT : ∀ s, 0 ≤ s → W s * (W β + D * (s - β)) ≤ W β * W β)
    (hE : avgSign (fun x => W (X x)) = W 0 / 2) :
    avgSign (fun x => X x * W (X x)) ≤ a / 2 := by
  rcases hD.lt_or_eq with hD' | hD'
  · have h1 : avgSign (fun x => (W β - D * β) * W (X x) + D * (X x * W (X x)))
        ≤ avgSign (fun _ : Fin N → ℝ => W β * W β) :=
      avgSign_mono fun x => by
        calc (W β - D * β) * W (X x) + D * (X x * W (X x))
            = W (X x) * (W β + D * (X x - β)) := by ring
          _ ≤ W β * W β := hT (X x) (hX x)
    rw [avgSign_add_mul, avgSign_const, hE] at h1
    have h2 := mul_nonneg (hW β) (sub_nonneg.2 hWβ)
    have h3 : D * β * (W 0 / 2) = D * a / 2 := by rw [← hβp]; ring
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hD' (sub_pos.2 hcon)]
  · subst hD'
    have h0 := hT 0 le_rfl
    have hWβ0 : W β = 0 := by
      by_contra hne
      have hpos : 0 < W β := lt_of_le_of_ne (hW β) (Ne.symm hne)
      nlinarith [mul_pos hp hpos, mul_le_mul_of_nonneg_left hWβ hpos.le]
    have h1 : avgSign (fun x => X x * W (X x)) ≤ avgSign (fun x => β * W (X x)) := by
      refine avgSign_mono fun x => ?_
      rcases le_total (X x) β with hx | hx
      · exact mul_le_mul_of_nonneg_right hx (hW _)
      · have h4 : W (X x) ≤ W β := hanti (Set.mem_Ici.2 hβ) (Set.mem_Ici.2 (hX x)) hx
        have h5 : W (X x) = 0 := le_antisymm (by linarith) (hW _)
        rw [h5, mul_zero, mul_zero]
    rw [avgSign_const_mul, hE] at h1
    have h6 : β * (W 0 / 2) = a / 2 := by rw [← hβp]; ring
    linarith

/-! ### The function `g` -/

/-- `sgn t * (1 - |t|)₊`: on `[-1, 1]` the difference of the sign of `t` and `t`. -/
noncomputable def g (t : ℝ) : ℝ :=
  if 0 < t then max (1 - t) 0 else if t < 0 then -max (1 + t) 0 else 0

theorem g_of_pos {t : ℝ} (h : 0 < t) : g t = max (1 - t) 0 := by simp [g, h]

theorem g_of_neg {t : ℝ} (h : t < 0) : g t = -max (1 + t) 0 := by
  simp [g, h, not_lt.2 h.le]

theorem g_zero : g 0 = 0 := by simp [g]

theorem g_neg (t : ℝ) : g (-t) = -g t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [g_of_neg h, g_of_pos (neg_pos.2 h), neg_neg, sub_neg_eq_add]
  · subst h
    simp [g_zero]
  · rw [g_of_pos h, g_of_neg (neg_neg_of_pos h), ← sub_eq_add_neg]

theorem g_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ g t := by
  rcases h.lt_or_eq with h | h
  · rw [g_of_pos h]
    exact le_max_right _ _
  · rw [← h, g_zero]

theorem g_nonpos {t : ℝ} (h : t ≤ 0) : g t ≤ 0 := by
  have := g_nonneg (neg_nonneg.2 h)
  rw [g_neg] at this
  linarith

theorem abs_g_le (t : ℝ) : |g t| ≤ 1 := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [g_of_neg h, abs_neg]
    exact abs_le.2 ⟨by linarith [le_max_right (1 + t) 0], max_le (by linarith) (by norm_num)⟩
  · rw [h, g_zero]
    norm_num
  · rw [g_of_pos h]
    exact abs_le.2 ⟨by linarith [le_max_right (1 - t) 0], max_le (by linarith) (by norm_num)⟩

theorem abs_gg_le (s t : ℝ) : |g s * g t| ≤ 1 := by
  rw [abs_mul]
  calc |g s| * |g t| ≤ 1 * 1 := mul_le_mul (abs_g_le s) (abs_g_le t) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem g_eq_zero {t : ℝ} (h : 1 < |t|) : g t = 0 := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [abs_of_neg ht] at h
    rw [g_of_neg ht, max_eq_right (by linarith), neg_zero]
  · rw [ht, g_zero]
  · rw [abs_of_pos ht] at h
    rw [g_of_pos ht, max_eq_right (by linarith)]

theorem g_eq {t : ℝ} (h : |t| ≤ 1) (h0 : t ≠ 0) : g t = sg (decide (0 < t)) - t := by
  obtain ⟨hl, hr⟩ := abs_le.1 h
  rw [sg_dec]
  by_cases h1 : 0 < t
  · simp only [h1, ↓reduceIte]
    rw [g_of_pos h1, max_eq_left (by linarith)]
  · have h2 : t < 0 := lt_of_le_of_ne (not_lt.1 h1) h0
    simp only [h1, ↓reduceIte]
    rw [g_of_neg h2, max_eq_left (by linarith)]
    ring

theorem g_mul_self_le {t : ℝ} (h : |t| ≤ 1) : g t * g t ≤ (1 - |t|) ^ 2 := by
  obtain ⟨hl, hr⟩ := abs_le.1 h
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [g_of_neg ht, abs_of_neg ht, max_eq_left (by linarith)]
    exact le_of_eq (by ring)
  · rw [ht, g_zero, mul_zero]
    exact sq_nonneg _
  · rw [g_of_pos ht, abs_of_pos ht, max_eq_left (by linarith)]
    exact le_of_eq (by ring)

theorem measurable_g : Measurable g := by
  unfold g
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_const.sub measurable_id).max measurable_const)
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      ((measurable_const.add measurable_id).max measurable_const).neg measurable_const)

/-- On the slice the solved coordinate contributes `b₀ sgn + R`. -/
theorem g_slice {R b0 : ℝ} (hb0 : 0 < b0) (hin : |R| ≤ b0) (hR : R ≠ 0) :
    b0 * g (-R / b0) = b0 * sg (decide (R < 0)) + R := by
  have h1 : |(-R / b0)| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos hb0]
    exact (div_le_one hb0).2 hin
  have h2 : -R / b0 ≠ 0 := div_ne_zero (neg_ne_zero.2 hR) hb0.ne'
  have e : b0 * (-R / b0) = -R := by field_simp
  rw [g_eq h1 h2, mul_sub, e, sg_dec, sg_dec]
  by_cases hneg : R < 0
  · have hpos : 0 < -R / b0 := div_pos (neg_pos.2 hneg) hb0
    simp only [hpos, hneg, ↓reduceIte]
    ring
  · have hnpos : ¬ 0 < -R / b0 :=
      not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hneg]) hb0.le)
    simp only [hnpos, hneg, ↓reduceIte]
    ring

/-! ### Reflection of the cube into an orthant -/

/-- The reflection `u ↦ (e - u) / 2` of the cube into the orthant with the signs `e`. -/
noncomputable def mirror (e : Fin N → Bool) (u : Fin N → ℝ) : Fin N → ℝ :=
  fun j => (sg (e j) - u j) / 2

/-- The half-line with the sign `e`. -/
def half : Bool → Set ℝ
  | true => Set.Ioi 0
  | false => Set.Iic 0

theorem measurableSet_half (e : Bool) : MeasurableSet (half e) := by
  cases e
  · exact measurableSet_Iic
  · exact measurableSet_Ioi

theorem mem_half {e : Bool} {t : ℝ} : t ∈ half e ↔ (e = true ↔ 0 < t) := by
  cases e <;> simp [half]

/-- The orthant with the signs `e`. -/
def orth (e : Fin N → Bool) : Set (Fin N → ℝ) := Set.pi Set.univ fun j => half (e j)

theorem mem_orth {e : Fin N → Bool} {v : Fin N → ℝ} :
    v ∈ orth e ↔ ∀ j, (e j = true ↔ 0 < v j) := by
  simp [orth, mem_half]

theorem measurableSet_orth (e : Fin N → Bool) : MeasurableSet (orth e) :=
  MeasurableSet.univ_pi fun _ => measurableSet_half _

theorem lin_mirror (c : Fin N → ℝ) (e : Fin N → Bool) (u : Fin N → ℝ) :
    2 * lin c (mirror e u) = lin c (fun j => sg (e j)) - lin c u := by
  unfold lin mirror
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem unif_mirror_aux (ε : ℝ) (J : Set ℝ)
    (hJ : ∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 ↔ (ε - t) / 2 ∈ J) {s : Set ℝ} (hs : MeasurableSet s) :
    unif ((fun t => (ε - t) / 2) ⁻¹' s) = volume (s ∩ J) := by
  have hτ : Measurable fun t : ℝ => (ε - t) / 2 :=
    (measurable_const.sub measurable_id).div_const 2
  have h1 : (fun t : ℝ => (ε - t) / 2) ⁻¹' s ∩ Set.Icc (-1) 1
      = (fun t : ℝ => (-2⁻¹ : ℝ) * t) ⁻¹' ((fun y : ℝ => y + ε / 2) ⁻¹' (s ∩ J)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    rw [hJ t, show (-2⁻¹ : ℝ) * t + ε / 2 = (ε - t) / 2 by ring]
  have h2 : |((-2⁻¹ : ℝ))⁻¹| = 2 := by rw [inv_neg, inv_inv, abs_neg, abs_of_pos two_pos]
  rw [unif, smul_apply, Measure.restrict_apply (hτ hs), h1,
    Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right, h2,
    ENNReal.ofReal_ofNat, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem unif_mirror (e : Bool) {s : Set ℝ} (hs : MeasurableSet s) :
    unif ((fun t => (sg e - t) / 2) ⁻¹' s) = 2 * unif (s ∩ half e) := by
  have hunif : ∀ X : Set ℝ, MeasurableSet X →
      (2 : ENNReal) * unif X = volume (X ∩ Set.Icc (-1) 1) := fun X hX => by
    rw [unif, smul_apply, Measure.restrict_apply hX, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [hunif _ (hs.inter (measurableSet_half e))]
  cases e
  · rw [unif_mirror_aux (sg false) (Set.Icc (-1) 0) (fun t => ?_) hs]
    · congr 1
      ext t
      simp only [half, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h3⟩, h2, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h3, _⟩
        exact ⟨h1, h3, h2⟩
    · rw [sg_false]
      simp only [Set.mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [unif_mirror_aux (sg true) (Set.Icc 0 1) (fun t => ?_) hs]
    · have hset : s ∩ half true ∩ Set.Icc (-1) 1 = s ∩ Set.Ioc 0 1 := by
        ext t
        simp only [half, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, _, h4⟩
          exact ⟨h1, h2, h4⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h2⟩, by linarith, h3⟩
      rw [hset, ← Measure.restrict_apply hs, ← Measure.restrict_apply hs,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
    · rw [sg_true]
      simp only [Set.mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The reflected cube is the cube restricted to the orthant, scaled. -/
theorem map_mirror (e : Fin N → Bool) :
    (cube N).map (mirror e) = (2 : ENNReal) ^ N • (cube N).restrict (orth e) := by
  have hf : ∀ j : Fin N, Measurable fun t : ℝ => (sg (e j) - t) / 2 := fun j =>
    (measurable_const.sub measurable_id).div_const 2
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin N => unif)
    (f := fun j t => (sg (e j) - t) / 2) (fun j => (hf j).aemeasurable)
  change (cube N).map (fun u j => (sg (e j) - u j) / 2) = _
  rw [h1]
  refine Measure.pi_eq fun s hs => ?_
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), orth,
    ← Set.pi_inter_distrib, Measure.pi_pi, smul_eq_mul,
    show ∏ i, (unif.map fun t => (sg (e i) - t) / 2) (s i) = ∏ i, 2 * unif (s i ∩ half (e i)) from
      Finset.prod_congr rfl fun i _ => by
        rw [Measure.map_apply (hf i) (hs i), unif_mirror _ (hs i)],
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem real_mirror (e : Fin N → Bool) {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    (cube N).real (mirror e ⁻¹' A) = 2 ^ N * (cube N).real (A ∩ orth e) := by
  have hm : Measurable (mirror e) :=
    measurable_pi_iff.2 fun j => (measurable_const.sub (measurable_pi_apply j)).div_const 2
  have h := congrArg (fun μ : Measure (Fin N → ℝ) => μ A) (map_mirror e)
  simp only [Measure.map_apply hm hA, smul_apply, Measure.restrict_apply hA,
    smul_eq_mul] at h
  rw [measureReal_def, h, ENNReal.toReal_mul, measureReal_def]
  simp

/-! ### The key formula -/

/-- The part of the orthant with the signs `e j.succ` on which the solved coordinate has the
sign `e 0`. -/
def piece {k : ℕ} (b : Fin (k + 2) → ℝ) (e : Fin (k + 2) → Bool) : Set (Fin (k + 1) → ℝ) :=
  {v | |sg (e 0) * b 0 + 2 * lin (others b 0) v| ≤ b 0} ∩ orth fun j => e j.succ

theorem measurableSet_piece {k : ℕ} (b : Fin (k + 2) → ℝ) (e : Fin (k + 2) → Bool) :
    MeasurableSet (piece b e) :=
  (measurableSet_le (measurable_abs.comp (measurable_const.add ((measurable_lin _).const_mul 2)))
    measurable_const).inter (measurableSet_orth _)

theorem dens_sign {k : ℕ} (b : Fin (k + 2) → ℝ) (e : Fin (k + 2) → Bool) :
    dens b (lin b fun j => sg (e j))
      = 2 ^ (k + 1) * (cube (k + 1)).real (piece b e) / (2 * b 0) := by
  have hA : MeasurableSet
      {v : Fin (k + 1) → ℝ | |sg (e 0) * b 0 + 2 * lin (others b 0) v| ≤ b 0} :=
    measurableSet_le (measurable_abs.comp (measurable_const.add ((measurable_lin _).const_mul 2)))
      measurable_const
  have hset : {u : Fin (k + 1) → ℝ | |(lin b fun j => sg (e j)) - lin (others b 0) u| ≤ b 0}
      = mirror (fun j => e j.succ) ⁻¹'
        {v | |sg (e 0) * b 0 + 2 * lin (others b 0) v| ≤ b 0} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have h1 : lin b (fun j => sg (e j))
        = b 0 * sg (e 0) + lin (others b 0) (fun j => sg (e j.succ)) := lin_cons b _
    have h2 : 2 * lin (others b 0) (mirror (fun j => e j.succ) u)
        = lin (others b 0) (fun j => sg (e j.succ)) - lin (others b 0) u := lin_mirror _ _ _
    have h3 : lin b (fun j => sg (e j)) - lin (others b 0) u
        = sg (e 0) * b 0 + 2 * lin (others b 0) (mirror (fun j => e j.succ) u) := by
      rw [h1, h2]
      ring
    rw [h3]
  unfold dens
  rw [hset, real_mirror _ hA]
  rfl

/-- Off a null set, the integrand of the slice is constant on the pieces. -/
theorem piece_sum {k : ℕ} {b : Fin (k + 2) → ℝ} (hb : ∀ j, 0 < b j) (Ψ : ℝ → ℝ)
    {v : Fin (k + 1) → ℝ} (hbox : ∀ l, |v l| ≤ 1) (hne : ∀ l, v l ≠ 0)
    (hR : lin (others b 0) v ≠ 0) :
    Set.indicator {u : Fin (k + 1) → ℝ | |lin (others b 0) u| ≤ b 0}
        (fun u => Ψ (lin b fun j =>
          g ((Fin.insertNth 0 (-(lin (others b 0) u) / b 0) u : Fin (k + 2) → ℝ) j))) v
      = ∑ e : Fin (k + 2) → Bool, Ψ (lin b fun j => sg (e j)) * Set.indicator (piece b e) 1 v := by
  have hb0 := hb 0
  obtain ⟨R, hRdef⟩ : ∃ R, R = lin (others b 0) v := ⟨_, rfl⟩
  rw [← hRdef] at hR
  have hmem : ∀ e : Fin (k + 2) → Bool, v ∈ piece b e →
      |R| ≤ b 0 ∧ e = (Fin.cons (decide (R < 0)) (fun j => decide (0 < v j)) :
        Fin (k + 2) → Bool) := by
    rintro e ⟨h1, h2⟩
    have h1' : |sg (e 0) * b 0 + 2 * R| ≤ b 0 := by rw [hRdef]; exact h1
    obtain ⟨l1, l2⟩ := abs_le.1 h1'
    have h2' := mem_orth.1 h2
    have hcases : |R| ≤ b 0 ∧ e 0 = decide (R < 0) := by
      cases he : e 0
      · rw [he, sg_false] at l1 l2
        have hn : ¬ R < 0 := not_lt.2 (by linarith)
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, (decide_eq_false hn).symm⟩
      · rw [he, sg_true] at l1 l2
        have hn : R < 0 := lt_of_le_of_ne (by linarith) hR
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, (decide_eq_true hn).symm⟩
    refine ⟨hcases.1, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      exact hcases.2
    · rw [Fin.cons_succ]
      exact bool_eq_decide (h2' j)
  by_cases hin : |R| ≤ b 0
  · have hv0 : v ∈ {u : Fin (k + 1) → ℝ | |lin (others b 0) u| ≤ b 0} := by
      rw [Set.mem_ofPred_eq, ← hRdef]
      exact hin
    obtain ⟨e0, he0⟩ : ∃ e0 : Fin (k + 2) → Bool,
        e0 = (Fin.cons (decide (R < 0)) (fun j => decide (0 < v j)) : Fin (k + 2) → Bool) :=
      ⟨_, rfl⟩
    have e00 : e0 0 = decide (R < 0) := by rw [he0, Fin.cons_zero]
    have e0s : ∀ j : Fin (k + 1), e0 j.succ = decide (0 < v j) := fun j => by
      rw [he0, Fin.cons_succ]
    obtain ⟨m1, m2⟩ := abs_le.1 hin
    have hv : v ∈ piece b e0 := by
      refine ⟨?_, mem_orth.2 fun j => ?_⟩
      · show |sg (e0 0) * b 0 + 2 * lin (others b 0) v| ≤ b 0
        rw [← hRdef, e00, sg_dec]
        by_cases hneg : R < 0
        · simp only [hneg, ↓reduceIte]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · have hpos : 0 < R := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hR)
          simp only [hneg, ↓reduceIte]
          exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [e0s j]
        simp
    rw [Set.indicator_of_mem hv0, Finset.sum_eq_single e0]
    · rw [Set.indicator_of_mem hv, Pi.one_apply, mul_one]
      show Ψ (lin b fun j =>
        g ((Fin.insertNth 0 (-(lin (others b 0) v) / b 0) v : Fin (k + 2) → ℝ) j)) = _
      congr 1
      have hgv : (fun j => g (v j)) = fun j => sg (e0 j.succ) - v j := funext fun j => by
        rw [e0s j, g_eq (hbox j) (hne j)]
      rw [← hRdef, Fin.insertNth_zero', lin_cons b, lin_cons b (fun j => sg (e0 j))]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [e00, hgv, lin_sub, ← hRdef, g_slice hb0 hin hR]
      ring
    · intro e _ hne'
      rw [Set.indicator_of_notMem (fun h => hne' ((hmem e h).2.trans he0.symm)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hv0 : v ∉ {u : Fin (k + 1) → ℝ | |lin (others b 0) u| ≤ b 0} := by
      rw [Set.mem_ofPred_eq, ← hRdef]
      exact hin
    rw [Set.indicator_of_notMem hv0]
    symm
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Set.indicator_of_notMem (fun h => hin (hmem e h).1), mul_zero]

/-- KEY FORMULA: the mean over the signs of `Ψ(S) f(S)` is half a slice mean. -/
theorem key_formula {k : ℕ} {b : Fin (k + 2) → ℝ} (hb : ∀ j, 0 < b j) (Ψ : ℝ → ℝ) :
    avgSign (fun x => Ψ (lin b x) * dens b (lin b x))
      = slice b (fun w => Ψ (lin b fun j => g (w j))) 0 / 2 := by
  have hb0 := hb 0
  have hc : ∀ j, 0 < others b 0 j := fun j => hb _
  have hS : MeasurableSet {u : Fin (k + 1) → ℝ | |lin (others b 0) u| ≤ b 0} :=
    measurableSet_le (measurable_abs.comp (measurable_lin _)) measurable_const
  have hae : ∀ᵐ v ∂(cube (k + 1)),
      Set.indicator {u : Fin (k + 1) → ℝ | |lin (others b 0) u| ≤ b 0}
        (fun u => Ψ (lin b fun j =>
          g ((Fin.insertNth 0 (-(lin (others b 0) u) / b 0) u : Fin (k + 2) → ℝ) j))) v
      = ∑ e : Fin (k + 2) → Bool,
          Ψ (lin b fun j => sg (e j)) * Set.indicator (piece b e) 1 v := by
    filter_upwards [ae_cube (k + 1), ae_cube_ne (k + 1) 0, null_lin_eq hc 0] with v hbox hne hR
    exact piece_sum hb Ψ hbox hne hR
  have hsl : slice b (fun w => Ψ (lin b fun j => g (w j))) 0
      = (∑ e : Fin (k + 2) → Bool,
          Ψ (lin b fun j => sg (e j)) * (cube (k + 1)).real (piece b e)) / (2 * b 0) := by
    unfold slice
    congr 1
    rw [← integral_indicator hS]
    refine (integral_congr_ae hae).trans ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [integral_const_mul, integral_indicator_one (measurableSet_piece b e)]
    · intro e _
      exact ((integrable_const (1 : ℝ)).indicator (measurableSet_piece b e)).const_mul _
  rw [hsl]
  unfold avgSign
  rw [div_div, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  show Ψ (lin b fun j => sg (e j)) * dens b (lin b fun j => sg (e j)) / 2 ^ (k + 2) = _
  rw [dens_sign]
  field_simp
  ring

theorem mean_dens {k : ℕ} {b : Fin (k + 2) → ℝ} (hb : ∀ j, 0 < b j) :
    avgSign (fun x => dens b (lin b x)) = dens b 0 / 2 := by
  have h := key_formula hb (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  congr 1
  unfold slice dens
  rw [setIntegral_const, smul_eq_mul, mul_one]
  simp only [zero_sub, abs_neg]

theorem dens_abs {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (x : ℝ) : dens b |x| = dens b x := by
  rcases abs_choice x with h | h <;> rw [h]
  exact dens_neg hb x

/-! ### The first case -/

theorem win_eq_prob {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ j, 0 < c j) (x : ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    win (dens c) a x = (cube (n + 1)).real {u | |x - lin c u| ≤ a} := by
  have : {u : Fin (n + 1) → ℝ | |x - lin c u| ≤ a} = {u | lin c u ∈ Set.Icc (x - a) (x + a)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this, prob_eq_integral_dens hc measurableSet_Icc, win,
    intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

theorem two_mul_dens {k : ℕ} {b : Fin (k + 2) → ℝ} (hb : ∀ j, 0 < b j) (i : Fin (k + 2))
    (x : ℝ) : 2 * b i * dens b x = win (dens (others b i)) (b i) x := by
  have hbi := hb i
  rw [dens_eq (by omega) hb i x, win_eq_prob (c := others b i) (fun j => hb _) x hbi.le]
  field_simp

theorem case_one {k : ℕ} {b : Fin (k + 2) → ℝ} (hb : ∀ j, 0 < b j) (i : Fin (k + 2))
    (hp : 1 / 2 ≤ (cube (k + 1)).real {u | |lin (others b i) u| ≤ b i}) :
    avgSign (fun e => |lin b e| * dens b (lin b e)) ≤ 1 / 4 := by
  have ha := hb i
  have hc : ∀ j, 0 < others b i j := fun j => hb _
  have h := su_dens hc
  have hW : ∀ x, win (dens (others b i)) (b i) x = 2 * b i * dens b x := fun x =>
    (two_mul_dens hb i x).symm
  have hW0 : win (dens (others b i)) (b i) 0
      = (cube (k + 1)).real {u | |lin (others b i) u| ≤ b i} := by
    rw [win_eq_prob hc 0 ha.le]
    simp only [zero_sub, abs_neg]
  have hanti : AntitoneOn (win (dens (others b i)) (b i)) (Set.Ici 0) := by
    intro x hx y hy hxy
    rw [hW, hW]
    exact mul_le_mul_of_nonneg_left (dens_antitone hb hx hy hxy) (by positivity)
  obtain ⟨β, D, hβ, hD, hβp, hWβ, hT⟩ := h.case_one ha hanti (by rw [hW0]; exact hp)
    (by rw [hW0]; exact measureReal_le_one)
  have hmean : avgSign (fun x : Fin (k + 2) → ℝ => win (dens (others b i)) (b i) |lin b x|)
      = win (dens (others b i)) (b i) 0 / 2 := by
    have : (fun x : Fin (k + 2) → ℝ => win (dens (others b i)) (b i) |lin b x|)
        = fun x => 2 * b i * dens b (lin b x) := by
      funext x
      rw [hW, dens_abs hb]
    rw [this, avgSign_const_mul, mean_dens hb, hW]
    ring
  have key := avg_tangent (X := fun x : Fin (k + 2) → ℝ => |lin b x|) (fun x => abs_nonneg _)
    (fun s => by rw [hW]; exact mul_nonneg (by positivity) (dens_nonneg hb s)) hanti hD
    (by rw [hW0]; linarith) hβ.le hβp hWβ hT hmean
  have e : (fun x : Fin (k + 2) → ℝ => |lin b x| * win (dens (others b i)) (b i) |lin b x|)
      = fun x => 2 * b i * (|lin b x| * dens b (lin b x)) := by
    funext x
    rw [hW, dens_abs hb]
    ring
  rw [e, avgSign_const_mul] at key
  by_contra hcon
  push Not at hcon
  nlinarith [mul_lt_mul_of_pos_left hcon ha]

/-! ### The second case -/

/-- The slice mean is linear. -/
theorem slice_sum {b : Fin (m + 1) → ℝ} (i : Fin (m + 1)) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (φ : ι → (Fin (m + 1) → ℝ) → ℝ) (hφ : ∀ x, Measurable (φ x))
    (hbd : ∀ x, ∃ K, ∀ w, |φ x w| ≤ K) :
    slice b (fun w => ∑ x ∈ s, c x * φ x w) i = ∑ x ∈ s, c x * slice b (φ x) i := by
  unfold slice
  rw [integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, mul_div_assoc]
  · intro x _
    obtain ⟨K, hK⟩ := hbd x
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (C := K) (Measurable.aestronglyMeasurable ?_)
      (ae_of_all _ fun u => ?_)
    · exact (hφ x).comp
        (measurable_insertNth i ((measurable_lin _).neg.div_const _) measurable_id)
    · rw [Real.norm_eq_abs]
      exact hK _

/-- The mean of an odd bump of a shifted symmetric unimodal variable has the sign of the shift. -/
theorem sign_integral {n : ℕ} {c : Fin n → ℝ} (hc : ∀ j, 0 < c j) {a : ℝ} (ha : 0 < a) {y : ℝ}
    (hy : 0 ≤ y) : 0 ≤ ∫ v, g ((y + lin c v) / a) ∂(cube n) := by
  cases n with
  | zero =>
    refine integral_nonneg fun v => g_nonneg ?_
    have : lin c v = 0 := by simp [lin]
    rw [this, add_zero]
    positivity
  | succ n =>
    have h := su_dens hc
    rw [integral_lin hc (F := fun x => g ((y + x) / a))
      (measurable_g.comp ((measurable_const.add measurable_id).div_const a))]
    have hk : Measurable fun s : ℝ => g (s / a) := measurable_g.comp (measurable_id.div_const a)
    have hbd : ∀ᵐ s : ℝ, ‖g (s / a)‖ ≤ 1 := ae_of_all _ fun s => by
      rw [Real.norm_eq_abs]
      exact abs_g_le _
    have i1 : Integrable fun s => dens c (s - y) * g (s / a) :=
      (h.int.comp_sub_right y).mul_bdd hk.aestronglyMeasurable hbd
    have i2 : Integrable fun s => dens c (s + y) * g (s / a) :=
      (h.int.comp_add_right y).mul_bdd hk.aestronglyMeasurable hbd
    have e1 : ∫ x, dens c x * g ((y + x) / a) = ∫ s, dens c (s - y) * g (s / a) := by
      rw [← integral_sub_right_eq_self (fun x => dens c x * g ((y + x) / a)) y]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      show dens c (s - y) * g ((y + (s - y)) / a) = _
      rw [add_sub_cancel]
    have e2 : ∫ x, dens c x * g ((y + x) / a) = -∫ s, dens c (s + y) * g (s / a) := by
      rw [← integral_neg_eq_self (fun x => dens c x * g ((y + x) / a)) volume,
        ← integral_add_right_eq_self (fun x => dens c (-x) * g ((y + -x) / a)) y, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      show dens c (-(s + y)) * g ((y + -(s + y)) / a) = -(dens c (s + y) * g (s / a))
      rw [h.even, show (y + -(s + y)) / a = -(s / a) by ring, g_neg]
      ring
    have e3 : 0 ≤ ∫ s, (dens c (s - y) * g (s / a) - dens c (s + y) * g (s / a)) := by
      refine integral_nonneg fun s => ?_
      show 0 ≤ dens c (s - y) * g (s / a) - dens c (s + y) * g (s / a)
      rw [← sub_mul]
      rcases le_total 0 s with hs | hs
      · refine mul_nonneg (sub_nonneg.2 (h.le_of_abs_le ?_)) (g_nonneg (div_nonneg hs ha.le))
        rw [abs_of_nonneg (by linarith : 0 ≤ s + y)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (h.le_of_abs_le ?_))
          (g_nonpos (div_nonpos_of_nonpos_of_nonneg hs ha.le))
        rw [abs_of_nonpos (by linarith : s - y ≤ 0)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [integral_sub i1 i2] at e3
    linarith

theorem sign_integral_neg {n : ℕ} (c : Fin n → ℝ) (a y : ℝ) :
    ∫ v, g ((-y + lin c v) / a) ∂(cube n) = -∫ v, g ((y + lin c v) / a) ∂(cube n) := by
  rw [← integral_neg_eq_self (fun v => g ((-y + lin c v) / a)) (cube n), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  show g ((-y + lin c (-v)) / a) = -g ((y + lin c v) / a)
  rw [lin_neg, ← g_neg]
  congr 1
  ring

/-- Cross terms are not positive. -/
theorem cross_le {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ j, 0 < c j) {a : ℝ} (ha : 0 < a)
    (j : Fin (n + 1)) :
    ∫ u in {u | |lin c u| ≤ a}, g (u j) * g (-(lin c u) / a) ∂(cube (n + 1)) ≤ 0 := by
  have hG : Measurable fun u : Fin (n + 1) → ℝ => g (u j) * g (lin c u / a) :=
    (measurable_g.comp (measurable_pi_apply j)).mul
      (measurable_g.comp ((measurable_lin c).div_const a))
  have hin : ∀ t : ℝ, 0 ≤ ∫ v, g t * g ((c j * t + lin (others c j) v) / a) ∂(cube n) := by
    intro t
    rw [integral_const_mul]
    rcases le_total 0 t with ht | ht
    · exact mul_nonneg (g_nonneg ht)
        (sign_integral (fun _ => hc _) ha (mul_nonneg (hc j).le ht))
    · have h1 := sign_integral (c := others c j) (fun l => hc _) ha (y := -(c j * t))
        (by nlinarith [hc j])
      rw [sign_integral_neg] at h1
      exact mul_nonneg_of_nonpos_of_nonpos (g_nonpos ht) (by linarith)
  have key : 0 ≤ ∫ u, g (u j) * g (lin c u / a) ∂(cube (n + 1)) := by
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unif) j).symm
    rw [← hmp.integral_comp' (g := fun u : Fin (n + 1) → ℝ => g (u j) * g (lin c u / a)),
      integral_prod]
    · refine integral_nonneg fun t => ?_
      refine (hin t).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun v => ?_)))
      change g t * g ((c j * t + lin (others c j) v) / a)
        = g ((j.insertNth t v : Fin (n + 1) → ℝ) j) * g (lin c (j.insertNth t v) / a)
      rw [Fin.insertNth_apply_same, lin_insertNth]
    · refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable ?_)
        (ae_of_all _ fun p => ?_)
      · exact hG.comp (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm.measurable
      · rw [Real.norm_eq_abs]
        exact abs_gg_le _ _
  have hneg : ∫ u, g (u j) * g (-(lin c u) / a) ∂(cube (n + 1))
      = -∫ u, g (u j) * g (lin c u / a) ∂(cube (n + 1)) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show g (u j) * g (-(lin c u) / a) = -(g (u j) * g (lin c u / a))
    rw [neg_div, g_neg]
    ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hneg]
  · linarith
  · intro u hu
    have : 1 < |(-(lin c u) / a)| := by
      rw [abs_div, abs_neg, abs_of_pos ha, one_lt_div ha]
      exact not_le.1 hu
    rw [g_eq_zero this, mul_zero]

/-- A polynomial above `max (X - 1/2) ((X - 1/2) / 2)`, `X = (1 - t)²`, with negative mean. -/
noncomputable def wpoly (t : ℝ) : ℝ := 1 / 2 - 2 * t + 2 * t ^ 2 - t ^ 3 + t ^ 4 / 4

theorem wpoly_eq (t : ℝ) : wpoly t = ((1 - t) ^ 2) ^ 2 / 4 + (1 - t) ^ 2 / 2 - 1 / 4 := by
  unfold wpoly
  ring

theorem continuous_wpoly : Continuous wpoly := by
  unfold wpoly
  fun_prop

theorem integral_wpoly {a : ℝ} (ha : 0 < a) : ∫ r in (0 : ℝ)..a, wpoly (r / a) = -a / 30 := by
  have h1 : ∫ t in (0 : ℝ)..1, wpoly t = -1 / 30 := by
    have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 1 := fun f hf =>
      hf.intervalIntegrable _ _
    have h2x : ∫ x in (0 : ℝ)..1, 2 * x = 1 := by
      have := intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := 1) (μ := volume) (2 : ℝ)
        (fun x : ℝ => x)
      rw [integral_id] at this
      rw [this]
      norm_num
    unfold wpoly
    rw [intervalIntegral.integral_add (f := fun t : ℝ => 1 / 2 - 2 * t + 2 * t ^ 2 - t ^ 3)
        (g := fun t : ℝ => t ^ 4 / 4) (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_sub (f := fun t : ℝ => 1 / 2 - 2 * t + 2 * t ^ 2)
        (g := fun t : ℝ => t ^ 3) (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_add (f := fun t : ℝ => 1 / 2 - 2 * t)
        (g := fun t : ℝ => 2 * t ^ 2) (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ) / 2)
        (g := fun t : ℝ => 2 * t) (hi _ (by fun_prop)) (hi _ (by fun_prop))]
    simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, integral_pow, h2x]
    norm_num
  rw [intervalIntegral.integral_comp_div wpoly ha.ne', zero_div, div_self ha.ne', h1, smul_eq_mul]
  ring

/-- Diagonal terms: the mean of `(1 - |R| / a)²` on `|R| ≤ a` is at most half the mass, if the
density at `a` is at least half the density at `0`. -/
theorem diag_le {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ j, 0 < c j) {a : ℝ} (ha : 0 < a)
    (hp : (cube (n + 1)).real {u | |lin c u| ≤ a} ≤ 1 / 2) :
    ∫ u in {u | |lin c u| ≤ a}, g (-(lin c u) / a) * g (-(lin c u) / a) ∂(cube (n + 1))
      ≤ (cube (n + 1)).real {u | |lin c u| ≤ a} / 2 := by
  have h := su_dens hc
  have hS : MeasurableSet {u : Fin (n + 1) → ℝ | |lin c u| ≤ a} :=
    measurableSet_le (measurable_abs.comp (measurable_lin _)) measurable_const
  have hpF := prob_abs hc a
  have hq0 : 0 ≤ dens c 0 := dens_nonneg hc 0
  have hqa : dens c 0 ≤ 2 * dens c a := by
    have htail := tail_mul_le hc ha.le
    have ht1 := prob_eq_integral_dens hc (measurableSet_Ioi (a := a))
    simp only [Set.mem_Ioi] at ht1
    rw [ht1, h.tail ha.le, ← hpF] at htail
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 hp)]
  have hgm : Measurable fun x : ℝ => g (-x / a) * g (-x / a) - 1 / 2 :=
    (((measurable_g.comp (measurable_neg.div_const a))).mul
      (measurable_g.comp (measurable_neg.div_const a))).sub measurable_const
  have hFn : Measurable (Set.indicator (Set.Icc (-a) a)
      (fun x : ℝ => g (-x / a) * g (-x / a) - 1 / 2)) := hgm.indicator measurableSet_Icc
  have e1 : ∫ u, Set.indicator (Set.Icc (-a) a)
        (fun x : ℝ => g (-x / a) * g (-x / a) - 1 / 2) (lin c u) ∂(cube (n + 1))
      = (∫ u in {u | |lin c u| ≤ a}, g (-(lin c u) / a) * g (-(lin c u) / a) ∂(cube (n + 1)))
        - (cube (n + 1)).real {u | |lin c u| ≤ a} / 2 := by
    have e0 : (fun u : Fin (n + 1) → ℝ => Set.indicator (Set.Icc (-a) a)
          (fun x : ℝ => g (-x / a) * g (-x / a) - 1 / 2) (lin c u))
        = Set.indicator {u : Fin (n + 1) → ℝ | |lin c u| ≤ a}
          (fun u => g (-(lin c u) / a) * g (-(lin c u) / a) - 1 / 2) := by
      funext u
      by_cases hu : |lin c u| ≤ a
      · rw [Set.indicator_of_mem (show u ∈ {u : Fin (n + 1) → ℝ | |lin c u| ≤ a} from hu),
          Set.indicator_of_mem (abs_le.1 hu)]
      · rw [Set.indicator_of_notMem (show u ∉ {u : Fin (n + 1) → ℝ | |lin c u| ≤ a} from hu),
          Set.indicator_of_notMem (fun hh => hu (abs_le.2 hh))]
    rw [e0, integral_indicator hS, integral_sub _ (integrable_const _), setIntegral_const,
      smul_eq_mul]
    · ring
    · refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable ?_)
        (ae_of_all _ fun u => ?_)
      · exact (measurable_g.comp ((measurable_lin c).neg.div_const a)).mul
          (measurable_g.comp ((measurable_lin c).neg.div_const a))
      · rw [Real.norm_eq_abs]
        exact abs_gg_le _ _
  have hbound : ∀ x ∈ Set.Icc (-a) a,
      dens c x * (g (-x / a) * g (-x / a) - 1 / 2) ≤ dens c 0 * wpoly (|x| / a) := by
    intro x hx
    have hxa : |x| ≤ a := abs_le.2 hx
    have ht0 : 0 ≤ |x| / a := div_nonneg (abs_nonneg x) ha.le
    have ht1 : |x| / a ≤ 1 := (div_le_one ha).2 hxa
    have habs : |(-x / a)| = |x| / a := by rw [abs_div, abs_neg, abs_of_pos ha]
    have hG := g_mul_self_le (t := -x / a) (by rw [habs]; exact ht1)
    rw [habs] at hG
    have hx0 : dens c x ≤ dens c 0 := h.le_of_abs_le (by rw [abs_zero]; exact abs_nonneg x)
    have hxa' : dens c a ≤ dens c x := h.le_of_abs_le (by rw [abs_of_pos ha]; exact hxa)
    have hqx : 0 ≤ dens c x := dens_nonneg hc x
    rw [wpoly_eq]
    obtain ⟨X, hXdef⟩ : ∃ X, X = (1 - |x| / a) ^ 2 := ⟨_, rfl⟩
    rw [← hXdef] at hG ⊢
    have hX0 : 0 ≤ X := by rw [hXdef]; positivity
    have hA : dens c x * (g (-x / a) * g (-x / a) - 1 / 2) ≤ dens c x * (X - 1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hqx
    refine hA.trans ?_
    by_cases hX : 1 / 2 ≤ X
    · have h1 : dens c x * (X - 1 / 2) ≤ dens c 0 * (X - 1 / 2) :=
        mul_le_mul_of_nonneg_right hx0 (by linarith)
      have h2 : dens c 0 * (X - 1 / 2) ≤ dens c 0 * (X ^ 2 / 4 + X / 2 - 1 / 4) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (X - 1)]) hq0
      exact h1.trans h2
    · push Not at hX
      have h1 : 0 ≤ (2 * dens c x - dens c 0) * (1 / 2 - X) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ dens c 0 * X ^ 2 := mul_nonneg hq0 (sq_nonneg X)
      nlinarith
  have e3 : ∫ x in Set.Icc (-a) a, wpoly (|x| / a) = 2 * (-a / 30) := by
    have i1 := integral_comp_abs (f := fun r => Set.indicator (Set.Iic a)
      (fun r => wpoly (r / a)) r)
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le ha.le, integral_wpoly ha] at i1
    rw [← i1, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (Set.Icc (-a) a).indicator (fun x => wpoly (|x| / a)) x
      = (Set.Iic a).indicator (fun r => wpoly (r / a)) |x|
    by_cases hx : |x| ≤ a
    · rw [Set.indicator_of_mem (abs_le.1 hx),
        Set.indicator_of_mem (show |x| ∈ Set.Iic a from hx)]
    · rw [Set.indicator_of_notMem (fun hh => hx (abs_le.2 hh)),
        Set.indicator_of_notMem (show |x| ∉ Set.Iic a from hx)]
  have e2 : ∫ x, dens c x * Set.indicator (Set.Icc (-a) a)
        (fun x : ℝ => g (-x / a) * g (-x / a) - 1 / 2) x
      = ∫ x in Set.Icc (-a) a, dens c x * (g (-x / a) * g (-x / a) - 1 / 2) := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Set.Icc (-a) a
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, mul_zero]
  have hmain : ∫ x in Set.Icc (-a) a, dens c x * (g (-x / a) * g (-x / a) - 1 / 2)
      ≤ ∫ x in Set.Icc (-a) a, dens c 0 * wpoly (|x| / a) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Icc hbound
    · refine (h.int.mul_bdd (c := 2) hgm.aestronglyMeasurable (ae_of_all _ fun x => ?_)).integrableOn
      rw [Real.norm_eq_abs]
      have := abs_le.1 (abs_gg_le (-x / a) (-x / a))
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    · exact (continuous_const.mul
        (continuous_wpoly.comp (continuous_abs.div_const a))).integrableOn_Icc
  rw [← sub_nonpos, ← e1, integral_lin hc hFn, e2]
  refine hmain.trans ?_
  rw [integral_const_mul, e3]
  nlinarith

theorem slice_gg_le {k : ℕ} {b : Fin (k + 2) → ℝ} (hb : ∀ j, 0 < b j)
    (hp : ∀ i, (cube (k + 1)).real {u | |lin (others b i) u| ≤ b i} ≤ 1 / 2)
    (j l : Fin (k + 2)) :
    slice b (fun w => g (w j) * g (w l)) 0 ≤ if j = l then dens b 0 / 2 else 0 := by
  have hφ : Measurable fun w : Fin (k + 2) → ℝ => g (w j) * g (w l) :=
    (measurable_g.comp (measurable_pi_apply j)).mul (measurable_g.comp (measurable_pi_apply l))
  rw [slice_eq (by omega) hb hφ ⟨1, fun u _ => abs_gg_le _ _⟩ 0 l]
  have hbl := hb l
  have hc : ∀ i, 0 < others b l i := fun i => hb _
  rcases eq_or_ne j l with rfl | hjl
  · have hd := diag_le hc hbl (hp j)
    have hM := dens_eq (by omega) hb j 0
    simp only [zero_sub, abs_neg] at hM
    simp only [↓reduceIte]
    rw [hM]
    unfold slice
    simp only [Fin.insertNth_apply_same]
    calc _ ≤ (cube (k + 1)).real {u | |lin (others b j) u| ≤ b j} / 2 / (2 * b j) :=
          (div_le_div_iff_of_pos_right (by positivity)).2 hd
      _ = _ := by ring
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjl
    simp only [hjl, ↓reduceIte]
    unfold slice
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact div_nonpos_of_nonpos_of_nonneg (cross_le hc hbl j') (by positivity)

theorem second_moment {k : ℕ} {b : Fin (k + 2) → ℝ} (hb : ∀ j, 0 < b j)
    (hp : ∀ i, (cube (k + 1)).real {u | |lin (others b i) u| ≤ b i} ≤ 1 / 2) :
    avgSign (fun x => lin b x ^ 2 * dens b (lin b x)) ≤ (∑ j, b j ^ 2) * dens b 0 / 4 := by
  have hk := key_formula hb (fun s => s ^ 2)
  rw [hk]
  have hexp : (fun w : Fin (k + 2) → ℝ => (lin b fun j => g (w j)) ^ 2)
      = fun w => ∑ p : Fin (k + 2) × Fin (k + 2), (b p.1 * b p.2) * (g (w p.1) * g (w p.2)) := by
    funext w
    rw [Fintype.sum_prod_type, sq, lin, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, slice_sum (b := b) 0 Finset.univ (fun p : Fin (k + 2) × Fin (k + 2) => b p.1 * b p.2)
    (fun p w => g (w p.1) * g (w p.2))
    (fun p => (measurable_g.comp (measurable_pi_apply p.1)).mul
      (measurable_g.comp (measurable_pi_apply p.2)))
    (fun p => ⟨1, fun w => abs_gg_le _ _⟩)]
  have h1 : ∑ p : Fin (k + 2) × Fin (k + 2),
        (b p.1 * b p.2) * slice b (fun w => g (w p.1) * g (w p.2)) 0
      ≤ ∑ p : Fin (k + 2) × Fin (k + 2),
        (b p.1 * b p.2) * (if p.1 = p.2 then dens b 0 / 2 else 0) :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (slice_gg_le hb hp p.1 p.2)
      (mul_nonneg (hb _).le (hb _).le)
  have h2 : ∑ p : Fin (k + 2) × Fin (k + 2),
        (b p.1 * b p.2) * (if p.1 = p.2 then dens b 0 / 2 else 0)
      = (∑ j, b j ^ 2) * (dens b 0 / 2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sq]
  linarith

theorem case_two {k : ℕ} {b : Fin (k + 2) → ℝ} (hb : ∀ j, 0 < b j)
    (hp : ∀ i, (cube (k + 1)).real {u | |lin (others b i) u| ≤ b i} ≤ 1 / 2) :
    avgSign (fun e => |lin b e| * dens b (lin b e)) ≤ 1 / 4 := by
  have hM0 : 0 ≤ dens b 0 := dens_nonneg hb 0
  have hE0 := mean_dens hb
  have hE2 := second_moment hb hp
  have hQpos : 0 < ∑ j, b j ^ 2 :=
    Finset.sum_pos (fun j _ => by have := hb j; positivity) Finset.univ_nonempty
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = √(∑ l, b l ^ 2) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσdef]; exact Real.sqrt_pos.2 hQpos
  have hσ2 : σ * σ = ∑ l, b l ^ 2 := by rw [hσdef]; exact Real.mul_self_sqrt hQpos.le
  have hMσ : dens b 0 * σ ≤ 7 / 10 := by
    by_cases hh : ∀ j, b j ≤ σ / 2
    · rw [hσdef]
      exact dens_zero_le hb (by rw [← hσdef]; exact hh)
    · push Not at hh
      obtain ⟨j, hj⟩ := hh
      have hd := dens_eq (by omega) hb j 0
      simp only [zero_sub, abs_neg] at hd
      have hbj := hb j
      have hpj : dens b 0 * (2 * b j) = (cube (k + 1)).real {u | |lin (others b j) u| ≤ b j} := by
        rw [hd]
        field_simp
      have := hp j
      nlinarith [mul_le_mul_of_nonneg_left (show σ ≤ 2 * b j by linarith) hM0]
  rw [← hσ2] at hE2
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = 7 / 10 * σ := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; positivity
  have h1 : avgSign (fun e => |lin b e| * dens b (lin b e))
      ≤ avgSign (fun e => θ / 2 * dens b (lin b e)
        + 1 / (2 * θ) * (lin b e ^ 2 * dens b (lin b e))) := by
    refine avgSign_mono fun x => ?_
    have hf := dens_nonneg hb (lin b x)
    have hle : |lin b x| ≤ θ / 2 + lin b x ^ 2 / (2 * θ) := by
      rw [← sub_nonneg]
      have : θ / 2 + lin b x ^ 2 / (2 * θ) - |lin b x| = (|lin b x| - θ) ^ 2 / (2 * θ) := by
        rw [← sq_abs (lin b x)]
        field_simp
        ring
      rw [this]
      positivity
    calc |lin b x| * dens b (lin b x)
        ≤ (θ / 2 + lin b x ^ 2 / (2 * θ)) * dens b (lin b x) :=
          mul_le_mul_of_nonneg_right hle hf
      _ = _ := by ring
  rw [avgSign_add_mul, hE0] at h1
  have h2 : 1 / (2 * θ) * avgSign (fun x => lin b x ^ 2 * dens b (lin b x))
      ≤ 1 / (2 * θ) * (σ * σ * dens b 0 / 4) :=
    mul_le_mul_of_nonneg_left hE2 (by positivity)
  have h3 : 1 / (2 * θ) * (σ * σ * dens b 0 / 4) = 5 / 28 * (dens b 0 * σ) := by
    rw [hθdef]
    field_simp
    ring
  have h4 : θ / 2 * (dens b 0 / 2) = 7 / 40 * (dens b 0 * σ) := by
    rw [hθdef]
    ring
  linarith

end Shepp.Key

namespace Shepp

variable {m N : ℕ}

/-- `S = ∑ ± b j` with random signs, `f` the density of `∑ b j * u j`. -/
theorem key_inequality (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) :
    avgSign (fun e => |lin b e| * dens b (lin b e)) ≤ 1 / 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  by_cases h : ∃ i, 1 / 2 ≤ (cube (k + 1)).real {u | |lin (others b i) u| ≤ b i}
  · obtain ⟨i, hi⟩ := h
    exact Key.case_one hb i hi
  · push Not at h
    exact Key.case_two hb fun i => (h i).le

end Shepp
