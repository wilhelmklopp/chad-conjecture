import Mathlib

/-!
# Stein's equation for `|y|` and the normal law with variance `1 / 3`

There is a bounded odd function `G` with `3 y G y - G' y = |y| - c`, where `c` is the first absolute
moment, `0 ≤ G' ≤ c`, and `G'` is Lipschitz.
-/

open MeasureTheory Set Filter Topology

namespace Shepp.Stein

/-- A function that decreases to `0` is not negative. -/
theorem nonneg_of_deriv {F F' : ℝ → ℝ} {a : ℝ} (hd : ∀ y, a < y → HasDerivAt F (F' y) y)
    (hn : ∀ y, a < y → F' y ≤ 0) (hl : Tendsto F atTop (𝓝 0)) {y : ℝ} (hy : a < y) : 0 ≤ F y := by
  have hanti : AntitoneOn F (Ioi a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi a)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro z hz
      rw [(hd z hz).deriv]; exact hn z hz
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop y] with z hz
  exact hanti hy (lt_of_lt_of_le hy hz) hz

/-- The Gaussian weight. -/
noncomputable def E (t : ℝ) : ℝ := Real.exp (-(3 / 2) * t ^ 2)

/-- Its inverse. -/
noncomputable def ei (t : ℝ) : ℝ := Real.exp (3 / 2 * t ^ 2)

theorem E_pos (t : ℝ) : 0 < E t := Real.exp_pos _
theorem ei_pos (t : ℝ) : 0 < ei t := Real.exp_pos _
theorem ei_mul_E (t : ℝ) : ei t * E t = 1 := by
  unfold ei E; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

theorem continuous_E : Continuous E := by unfold E; fun_prop
theorem continuous_ei : Continuous ei := by unfold ei; fun_prop

theorem hasDerivAt_E (y : ℝ) : HasDerivAt E (-(3 * y) * E y) y := by
  have h : HasDerivAt (fun t : ℝ => -(3 / 2) * t ^ 2) (-(3 * y)) y := by
    refine ((hasDerivAt_pow 2 y).const_mul (-(3 / 2) : ℝ)).congr_deriv ?_
    norm_num; ring
  exact h.exp.congr_deriv (by unfold E; ring)

theorem hasDerivAt_ei (y : ℝ) : HasDerivAt ei (3 * y * ei y) y := by
  have h : HasDerivAt (fun t : ℝ => 3 / 2 * t ^ 2) (3 * y) y := by
    refine ((hasDerivAt_pow 2 y).const_mul (3 / 2 : ℝ)).congr_deriv ?_
    norm_num; ring
  exact h.exp.congr_deriv (by unfold ei; ring)

theorem tendsto_mul_E : Tendsto (fun y : ℝ => y * E y) atTop (𝓝 0) := by
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 3 / 2) (by norm_num) 1
  have h2 := h.mono_left atTop_le_cocompact
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  rw [Real.rpow_one, abs_of_nonneg hy]; rfl

theorem tendsto_E : Tendsto E atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun y => (E_pos y).le) ?_ tendsto_mul_E
  filter_upwards [eventually_ge_atTop 1] with y hy
  exact le_mul_of_one_le_left (E_pos y).le hy

/-- The total mass on the half line. -/
noncomputable def T0 : ℝ := ∫ t in Ioi (0 : ℝ), E t

/-- The tail of the weight. -/
noncomputable def T (y : ℝ) : ℝ := T0 - ∫ t in (0 : ℝ)..y, E t

theorem T0_eq : T0 = √(Real.pi / (3 / 2)) / 2 := integral_gaussian_Ioi (3 / 2)

theorem T0_pos : 0 < T0 := by
  rw [T0_eq]; have := Real.pi_pos; positivity

theorem hasDerivAt_T (y : ℝ) : HasDerivAt T (-E y) y := by
  have := (intervalIntegral.integral_hasDerivAt_right (continuous_E.intervalIntegrable 0 y)
    (continuous_E.stronglyMeasurableAtFilter _ _) continuous_E.continuousAt).const_sub T0
  exact this

theorem tendsto_T : Tendsto T atTop (𝓝 0) := by
  have hi : IntegrableOn E (Ioi 0) := (integrable_exp_neg_mul_sq (b := 3 / 2) (by norm_num)).integrableOn
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_sub T0
  have e : T0 - ∫ t in Ioi (0 : ℝ), E t = 0 := sub_self _
  rw [e] at h
  exact h

theorem T_nonneg (y : ℝ) : 0 ≤ T y :=
  nonneg_of_deriv (a := y - 1) (fun z _ => hasDerivAt_T z)
    (fun z _ => by have := E_pos z; linarith) tendsto_T (by linarith)

theorem T_le {y : ℝ} (hy : 0 < y) : 3 * y * T y ≤ E y := by
  have h := nonneg_of_deriv (F := fun y => E y / (3 * y) - T y) (F' := fun y => -(E y / (3 * y ^ 2)))
    (a := 0) (fun z hz => by
      have h1 := ((hasDerivAt_E z).div ((hasDerivAt_id' z).const_mul 3) (by positivity)).sub
        (hasDerivAt_T z)
      refine h1.congr_deriv ?_
      have : z ≠ 0 := ne_of_gt hz
      field_simp; ring)
    (fun z hz => by
      have := E_pos z
      have hz' : 0 < z := hz
      have : 0 ≤ E z / (3 * z ^ 2) := by positivity
      linarith)
    (by
      have h1 : Tendsto (fun y : ℝ => E y / (3 * y)) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ tendsto_E
        · filter_upwards [eventually_gt_atTop 0] with y hy
          have := E_pos y; positivity
        · filter_upwards [eventually_ge_atTop 1] with y hy
          exact div_le_self (E_pos y).le (by linarith)
      simpa using h1.sub tendsto_T) hy
  have h' : T y ≤ E y / (3 * y) := by linarith
  rw [le_div_iff₀ (by positivity)] at h'
  linarith

theorem le_T {y : ℝ} (hy : 0 ≤ y) : y * E y ≤ (1 + 3 * y ^ 2) * T y := by
  have h := nonneg_of_deriv (F := fun y => T y - y * E y / (1 + 3 * y ^ 2))
    (F' := fun y => -(2 * E y / (1 + 3 * y ^ 2) ^ 2))
    (a := y - 1) (fun z _ => by
      have h1 : HasDerivAt (fun y : ℝ => 1 + 3 * y ^ 2) (6 * z) z := by
        refine (((hasDerivAt_pow 2 z).const_mul 3).const_add 1).congr_deriv ?_
        norm_num; ring
      have h2 := (hasDerivAt_T z).sub (((hasDerivAt_id' z).mul (hasDerivAt_E z)).div h1
        (by positivity))
      refine h2.congr_deriv ?_
      simp only [Pi.mul_apply]
      field_simp; ring)
    (fun z _ => by
      have := E_pos z
      have : 0 ≤ 2 * E z / (1 + 3 * z ^ 2) ^ 2 := by positivity
      linarith)
    (by
      have h1 : Tendsto (fun y : ℝ => y * E y / (1 + 3 * y ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ tendsto_mul_E
        · filter_upwards [eventually_ge_atTop 0] with y hy
          have := E_pos y; positivity
        · filter_upwards [eventually_ge_atTop 0] with y hy
          exact div_le_self (mul_nonneg hy (E_pos y).le) (by nlinarith)
      simpa using tendsto_T.sub h1) (show y - 1 < y by linarith)
  have h' : y * E y / (1 + 3 * y ^ 2) ≤ T y := by linarith
  rw [div_le_iff₀ (by positivity)] at h'
  linarith

/-- The first absolute moment. -/
noncomputable def c0 : ℝ := 1 / (3 * T0)

theorem c0_pos : 0 < c0 := by have := T0_pos; unfold c0; positivity

theorem c0_le : c0 ≤ 4607 / 10000 := by
  have h : 14471 / 10000 ≤ √(Real.pi / (3 / 2)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by norm_num)]
    have := Real.pi_gt_d6
    norm_num at this ⊢; linarith
  have h1 : 14471 / 20000 ≤ T0 := by rw [T0_eq]; linarith
  unfold c0
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem c0_mul : c0 * T0 = 1 / 3 := by
  have := T0_pos
  unfold c0; field_simp

theorem integral_abs_ei {y : ℝ} (hy : 0 ≤ y) : ∫ t in (0 : ℝ)..y, |t| * ei t = (ei y - 1) / 3 := by
  have h1 : ∫ t in (0 : ℝ)..y, |t| * ei t = ∫ t in (0 : ℝ)..y, t * ei t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hy] at ht
    simp only [abs_of_nonneg ht.1]
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ei t / 3)
    (fun t _ => ((hasDerivAt_ei t).div_const 3).congr_deriv (by ring))
    (Continuous.intervalIntegrable (by have := continuous_ei; fun_prop) _ _)]
  simp [ei]; ring

/-- The solution. -/
noncomputable def G (y : ℝ) : ℝ :=
  c0 * (ei y * ∫ t in (0 : ℝ)..y, E t) - ∫ t in (0 : ℝ)..y, |t| * ei t

/-- Its derivative. -/
noncomputable def G' (y : ℝ) : ℝ := c0 * (3 * y * ei y * ∫ t in (0 : ℝ)..y, E t) + c0 - |y| * ei y

theorem hasDerivAt_G (y : ℝ) : HasDerivAt G (G' y) y := by
  have h1 := intervalIntegral.integral_hasDerivAt_right (continuous_E.intervalIntegrable 0 y)
    (continuous_E.stronglyMeasurableAtFilter _ _) continuous_E.continuousAt
  have hc : Continuous fun t : ℝ => |t| * ei t := continuous_abs.mul continuous_ei
  have h2 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ((((hasDerivAt_ei y).mul h1).const_mul c0).sub h2).congr_deriv ?_
  have := ei_mul_E y
  unfold G'
  linear_combination c0 * this

theorem G_eq {y : ℝ} (hy : 0 ≤ y) : G y = 1 / 3 - c0 * (ei y * T y) := by
  unfold G T
  rw [integral_abs_ei hy]
  linear_combination (ei y) * c0_mul

theorem G'_eq {y : ℝ} (hy : 0 ≤ y) : G' y = c0 * (1 - 3 * y * (ei y * T y)) := by
  unfold G' T
  rw [abs_of_nonneg hy]
  linear_combination (3 * y * ei y) * c0_mul

theorem J_neg (y : ℝ) : ∫ t in (0 : ℝ)..-y, E t = -∫ t in (0 : ℝ)..y, E t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := y) E
  have h2 : ∫ t in (0 : ℝ)..y, E (-t) = ∫ t in (0 : ℝ)..y, E t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [E]
  rw [h2, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

theorem G_neg (y : ℝ) : G (-y) = -G y := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := y) fun t => |t| * ei t
  have h2 : ∫ t in (0 : ℝ)..y, |(-t)| * ei (-t) = ∫ t in (0 : ℝ)..y, |t| * ei t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [ei]
  rw [h2, neg_zero] at h
  have e : ei (-y) = ei y := by simp [ei]
  unfold G
  rw [J_neg, e, intervalIntegral.integral_symm (-y) 0, ← h]
  ring

theorem G'_neg (y : ℝ) : G' (-y) = G' y := by
  have e : ei (-y) = ei y := by simp [ei]
  unfold G'
  rw [J_neg, e, abs_neg]; ring

theorem G'_abs (y : ℝ) : G' |y| = G' y := by
  rcases abs_choice y with h | h <;> rw [h]
  exact G'_neg y

theorem G'_bounds (y : ℝ) : 0 ≤ G' y ∧ G' y ≤ c0 := by
  rw [← G'_abs, G'_eq (abs_nonneg y)]
  have h0 := abs_nonneg y
  have hc := c0_pos
  have hM : 0 ≤ ei |y| * T |y| := mul_nonneg (ei_pos _).le (T_nonneg _)
  have h1 : 3 * |y| * (ei |y| * T |y|) ≤ 1 := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · have := mul_le_mul_of_nonneg_left (T_le h) (ei_pos |y|).le
      rw [ei_mul_E] at this
      linarith
  constructor
  · exact mul_nonneg hc.le (by linarith)
  · refine mul_le_of_le_one_right hc.le ?_
    have : 0 ≤ 3 * |y| * (ei |y| * T |y|) := by positivity
    linarith

theorem G_zero : G 0 = 0 := by simp [G]

theorem G_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ G y := by
  have hmono : Monotone G := monotone_of_deriv_nonneg (fun z => (hasDerivAt_G z).differentiableAt)
    fun z => by rw [(hasDerivAt_G z).deriv]; exact (G'_bounds z).1
  rw [← G_zero]; exact hmono hy

theorem abs_G_le (y : ℝ) : |G y| ≤ 1 / 3 := by
  have key : ∀ y : ℝ, 0 ≤ y → |G y| ≤ 1 / 3 := by
    intro y hy
    rw [abs_of_nonneg (G_nonneg hy), G_eq hy]
    have : 0 ≤ c0 * (ei y * T y) :=
      mul_nonneg c0_pos.le (mul_nonneg (ei_pos _).le (T_nonneg _))
    linarith
  rcases le_total 0 y with h | h
  · exact key y h
  · have := key (-y) (by linarith)
    rwa [G_neg, abs_neg] at this

theorem G_ode (y : ℝ) : 3 * y * G y = G' y + |y| - c0 := by
  have key : ∀ y : ℝ, 0 ≤ y → 3 * y * G y = G' y + |y| - c0 := by
    intro y hy
    rw [G_eq hy, G'_eq hy, abs_of_nonneg hy]; ring
  rcases le_total 0 y with h | h
  · exact key y h
  · have := key (-y) (by linarith)
    rw [G_neg, G'_neg, abs_neg] at this
    linarith

theorem G'_lip (a b : ℝ) : |G' b - G' a| ≤ |b - a| := by
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |G' y - G' x| ≤ |y - x| := by
    intro x y hx hy
    have hd : ∀ z ∈ Ici (0 : ℝ), HasDerivWithinAt G'
        (-(3 * c0) * (ei z * ((1 + 3 * z ^ 2) * T z - z * E z))) (Ici 0) z := by
      intro z hz
      have h1 : HasDerivAt (fun y => c0 * (1 - 3 * y * (ei y * T y)))
          (-(3 * c0) * (ei z * ((1 + 3 * z ^ 2) * T z - z * E z))) z := by
        have h2 := (hasDerivAt_ei z).mul (hasDerivAt_T z)
        have h3 := ((((hasDerivAt_id' z).const_mul 3).mul h2).const_sub 1).const_mul c0
        refine h3.congr_deriv ?_
        simp only [Pi.mul_apply]
        ring
      refine h1.hasDerivWithinAt.congr (fun w hw => G'_eq hw) (G'_eq hz)
    have hb : ∀ z ∈ Ici (0 : ℝ),
        ‖-(3 * c0) * (ei z * ((1 + 3 * z ^ 2) * T z - z * E z))‖ ≤ 1 := by
      intro z hz
      have hz0 : 0 ≤ z := hz
      have hc := c0_pos
      have h1 := le_T hz0
      have h2 : ei z * ((1 + 3 * z ^ 2) * T z - z * E z) ≤ ei z * T z := by
        refine mul_le_mul_of_nonneg_left ?_ (ei_pos z).le
        rcases hz0.eq_or_lt with h | h
        · rw [← h]; simp
        · nlinarith [T_le h]
      have h3 : c0 * (ei z * T z) ≤ 1 / 3 := by
        have := G_nonneg hz0
        rw [G_eq hz0] at this; linarith
      have h4 : 0 ≤ ei z * ((1 + 3 * z ^ 2) * T z - z * E z) :=
        mul_nonneg (ei_pos z).le (by linarith)
      rw [Real.norm_eq_abs, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left h2 hc.le
      linarith
    have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hx hy
    simpa using this
  rw [← G'_abs a, ← G'_abs b]
  exact (key _ _ (abs_nonneg _) (abs_nonneg _)).trans (abs_abs_sub_abs_le _ _)

theorem G_taylor (a b : ℝ) : |G b - G a - G' a * (b - a)| ≤ (b - a) ^ 2 := by
  have hd : ∀ z ∈ uIcc a b, HasDerivWithinAt (fun z => G z - G' a * z) (G' z - G' a) (uIcc a b) z := by
    intro z _
    refine ((hasDerivAt_G z).sub ((hasDerivAt_id' z).const_mul (G' a))).hasDerivWithinAt.congr_deriv ?_
    ring
  have hb : ∀ z ∈ uIcc a b, ‖G' z - G' a‖ ≤ |b - a| := by
    intro z hz
    refine (G'_lip a z).trans ?_
    exact abs_sub_left_of_mem_uIcc hz
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb left_mem_uIcc
    right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul_abs_self] at this
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  congr 1; ring

end Shepp.Stein
