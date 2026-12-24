import Shepp.Exponents.Basic

/-!
# The deletion identity

Proof of `Fc b + ∑ i, (Lam b - Lam (others b i)) = 1 - qq b + JJ b` and of the induction that turns the
main inequality into the bound for random times.

With `w = (e + u) / 2` as in `Shepp.Ceiling.Continuous` the mean of `e 0 * sgn Σ * P(|Z| < |Σ|)` is
`∫ sn (w 0) * sn (lin b w)`, and integration over `w 0` gives `E bump (b 0) (Z_C) / b 0`, where
`bump a z = (a - |z|)⁺` and `C` are the magnitudes without `b 0` (`signed_eq`). For a function of `Z_C`
alone the deletion of a coordinate is an integration by parts (`bump_delete`). The sum of the resulting
terms is the mean of `4 * e 0 * Σ * dens b Σ` (`signed_dens`). The rest is `Fc_eq`.
-/

open MeasureTheory Finset

namespace Shepp

open ContinuousModel (sn sig)

variable {m N : ℕ}

namespace Deletion

/-! ### One coordinate -/

/-- `(a - |z|)⁺`. -/
noncomputable def bump (a z : ℝ) : ℝ := max (a - |z|) 0

/-- The derivative of `bump a`. -/
noncomputable def dbump (a z : ℝ) : ℝ := if |z| ≤ a then -sn z else 0

theorem continuous_bump (a : ℝ) : Continuous (bump a) := by
  unfold bump
  fun_prop

theorem abs_bump_le {a : ℝ} (ha : 0 ≤ a) (z : ℝ) : |bump a z| ≤ a := by
  unfold bump
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [abs_nonneg z]) ha

theorem measurable_dbump (a : ℝ) : Measurable (dbump a) := by
  unfold dbump
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    ContinuousModel.measurable_sn.neg measurable_const

theorem abs_dbump_le (a z : ℝ) : |dbump a z| ≤ 1 := by
  unfold dbump
  split_ifs
  · rw [abs_neg, ContinuousModel.abs_sn]
  · simp

theorem hasDerivAt_abs_sn {z : ℝ} (hz : z ≠ 0) : HasDerivAt (fun y : ℝ => |y|) (sn z) z := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [ContinuousModel.sn_of_neg h]
    exact hasDerivAt_abs_neg h
  · rw [ContinuousModel.sn_of_nonneg h.le]
    exact hasDerivAt_abs_pos h

theorem hasDerivAt_bump {a z : ℝ} (hz : z ≠ 0) (ha : |z| ≠ a) :
    HasDerivAt (bump a) (dbump a z) z := by
  rcases lt_or_gt_of_ne ha with h | h
  · have h1 : HasDerivAt (fun y : ℝ => a - |y|) (-sn z) z := (hasDerivAt_abs_sn hz).const_sub a
    have h2 : dbump a z = -sn z := ite_eq_left h.le
    rw [h2]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const h] with y hy
    exact max_eq_left (by linarith)
  · have h2 : dbump a z = 0 := ite_eq_right (not_le.2 h)
    rw [h2]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt h] with y hy
    exact max_eq_right (by linarith)

/-- The fundamental theorem on the two halves of `[-1, 1]`. -/
theorem unif_ftc {F₁ F₂ f : ℝ → ℝ} {s : Set ℝ} (hs : s.Countable) (h1 : Continuous F₁)
    (h2 : Continuous F₂) (d1 : ∀ x, x ∉ s → x < 0 → HasDerivAt F₁ (f x) x)
    (d2 : ∀ x, x ∉ s → 0 < x → HasDerivAt F₂ (f x) x) (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |x| ≤ 1 → |f x| ≤ C) :
    ∫ t, f t ∂unif = (F₁ 0 - F₁ (-1) + (F₂ 1 - F₂ 0)) / 2 := by
  have hi : ∀ x y : ℝ, -1 ≤ x → x ≤ y → y ≤ 1 → IntervalIntegrable f volume x y := by
    intro x y hx hxy hy
    refine (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun t ht => ?_)
    rw [Set.uIoc_of_le hxy] at ht
    exact hC t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have i1 := hi (-1) 0 le_rfl (by norm_num) (by norm_num)
  have i2 := hi 0 1 (by norm_num) (by norm_num) le_rfl
  have e1 : ∫ t in (-1 : ℝ)..0, f t = F₁ 0 - F₁ (-1) :=
    integral_eq_of_hasDerivAt_off_countable_of_le F₁ f (by norm_num) hs h1.continuousOn
      (fun x hx => d1 x hx.2 hx.1.2) i1
  have e2 : ∫ t in (0 : ℝ)..1, f t = F₂ 1 - F₂ 0 :=
    integral_eq_of_hasDerivAt_off_countable_of_le F₂ f (by norm_num) hs h2.continuousOn
      (fun x hx => d2 x hx.2 hx.1.1) i2
  rw [ContinuousModel.integral_unif, ← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2]
  ring

theorem affine_ne {c r x y : ℝ} (hc : 0 < c) (h : x ≠ (y - r) / c) : c * x + r ≠ y := fun h' =>
  h ((eq_div_iff hc.ne').2 (by linarith))

theorem hasDerivAt_affine (c r x : ℝ) : HasDerivAt (fun t : ℝ => c * t + r) c x := by
  simpa using ((hasDerivAt_id x).const_mul c).add_const r

/-- Integration by parts for `bump` in one coordinate. -/
theorem unif_bump {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (r : ℝ) :
    ∫ t, (bump a (c * t + r) + c * (t - sn t) * dbump a (c * t + r)) ∂unif = bump a r := by
  have hd : ∀ x, x ∉ ({(0 - r) / c, (a - r) / c, (-a - r) / c} : Set ℝ) →
      HasDerivAt (fun t => bump a (c * t + r)) (dbump a (c * x + r) * c) x := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have h3 : |c * x + r| ≠ a := by
      intro h
      rcases (abs_eq ha).1 h with h | h
      · exact affine_ne hc hx.2.1 h
      · exact affine_ne hc hx.2.2 h
    exact (hasDerivAt_bump (affine_ne hc hx.1) h3).comp x (hasDerivAt_affine c r x)
  have hcont : Continuous fun t => bump a (c * t + r) :=
    (continuous_bump a).comp (by fun_prop)
  rw [unif_ftc (F₁ := fun t => (t + 1) * bump a (c * t + r))
    (F₂ := fun t => (t - 1) * bump a (c * t + r)) (C := a + c * 2)
    (s := {(0 - r) / c, (a - r) / c, (-a - r) / c}) (Set.toFinite _).countable
    ((continuous_id.add continuous_const).mul hcont) ((continuous_id.sub continuous_const).mul hcont)
    ?_ ?_ ?_ ?_]
  · simp only [mul_zero, zero_add, neg_add_cancel, zero_mul, sub_self]
    ring
  · intro x hx h0
    rw [ContinuousModel.sn_of_neg h0]
    exact (((hasDerivAt_id' x).add_const 1).mul (hd x hx)).congr_deriv (by ring)
  · intro x hx h0
    rw [ContinuousModel.sn_of_nonneg h0.le]
    exact (((hasDerivAt_id' x).sub_const 1).mul (hd x hx)).congr_deriv (by ring)
  · have hm : Measurable fun t : ℝ => c * t + r := by fun_prop
    exact (hcont.measurable).add (((measurable_id.sub ContinuousModel.measurable_sn).const_mul c).mul
      ((measurable_dbump a).comp hm))
  · intro x hx
    refine (abs_add_le _ _).trans (add_le_add (abs_bump_le ha _) ?_)
    rw [abs_mul, abs_mul, abs_of_pos hc]
    have h1 : |x - sn x| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [ContinuousModel.abs_sn]
      linarith
    calc c * |x - sn x| * |dbump a (c * x + r)| ≤ c * 2 * 1 := by
          gcongr
          exact abs_dbump_le _ _
      _ = c * 2 := mul_one _

/-- The mean of the product of two signs. -/
theorem unif_sn_sn {c : ℝ} (hc : 0 < c) (r : ℝ) :
    ∫ t, sn t * sn (c * t + r) ∂unif = bump c r / c := by
  have hd : ∀ x, x ∉ ({(0 - r) / c} : Set ℝ) →
      HasDerivAt (fun t => |c * t + r| / c) (sn (c * x + r)) x := by
    intro x hx
    have h := ((hasDerivAt_abs_sn (affine_ne hc hx)).comp x (hasDerivAt_affine c r x)).div_const c
    rwa [mul_div_cancel_right₀ _ hc.ne'] at h
  have hcont : Continuous fun t => |c * t + r| / c := by fun_prop
  rw [unif_ftc (F₁ := fun t => -(|c * t + r| / c)) (F₂ := fun t => |c * t + r| / c) (C := 1)
    (s := {(0 - r) / c}) (Set.countable_singleton _) hcont.neg hcont ?_ ?_ ?_ ?_]
  · have h1 : |c * 1 + r| + |c * -1 + r| - 2 * |c * 0 + r| = 2 * bump c r := by
      unfold bump
      rcases abs_cases (c * 1 + r) with h | h <;> rcases abs_cases (c * -1 + r) with h' | h' <;>
        rcases abs_cases (c * 0 + r) with h'' | h'' <;> rcases abs_cases r with h3 | h3 <;>
        rcases max_cases (c - |r|) 0 with h4 | h4 <;> linarith
    have h2 : bump c r = (|c * 1 + r| + |c * -1 + r| - 2 * |c * 0 + r|) / 2 := by linarith
    rw [h2]
    ring
  · intro x hx h0
    rw [ContinuousModel.sn_of_neg h0, neg_one_mul]
    exact (hd x hx).neg
  · intro x hx h0
    rw [ContinuousModel.sn_of_nonneg h0.le, one_mul]
    exact hd x hx
  · have hm : Measurable fun t : ℝ => c * t + r := by fun_prop
    exact ContinuousModel.measurable_sn.mul (ContinuousModel.measurable_sn.comp hm)
  · intro x _
    rw [abs_mul, ContinuousModel.abs_sn, ContinuousModel.abs_sn, one_mul]

/-! ### Deleting a coordinate of the bump -/

theorem integrable_bump {a : ℝ} (ha : 0 ≤ a) (c : Fin N → ℝ) :
    Integrable (fun u => bump a (lin c u)) (cube N) :=
  ContinuousModel.integrable_of_bdd ((continuous_bump a).measurable.comp
    (ContinuousModel.measurable_lin c)) fun u => abs_bump_le ha (lin c u)

theorem integrable_part (a : ℝ) (c : Fin N → ℝ) (i : Fin N) :
    Integrable (fun w => c i * (w i - sn (w i)) * dbump a (lin c w)) (cube N) := by
  have hm : Measurable fun w : Fin N → ℝ => c i * (w i - sn (w i)) * dbump a (lin c w) :=
    (((measurable_pi_apply i).sub (ContinuousModel.measurable_sn.comp
      (measurable_pi_apply i))).const_mul (c i)).mul
      ((measurable_dbump a).comp (ContinuousModel.measurable_lin c))
  refine Integrable.of_bound hm.aestronglyMeasurable (|c i| * 2) ?_
  filter_upwards [ContinuousModel.ae_mem_cube N] with w hw
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |w i - sn (w i)| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [ContinuousModel.abs_sn]
    linarith [abs_le.2 ⟨(hw i).1, (hw i).2.le⟩]
  calc |c i| * |w i - sn (w i)| * |dbump a (lin c w)| ≤ |c i| * 2 * 1 := by
        gcongr
        exact abs_dbump_le _ _
    _ = |c i| * 2 := mul_one _

theorem bump_delete {a : ℝ} (ha : 0 ≤ a) {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j)
    (i : Fin (m + 1)) :
    ∫ u, bump a (lin (others c i) u) ∂cube m
      = ∫ w, bump a (lin c w) ∂cube (m + 1)
        + ∫ w, c i * (w i - sn (w i)) * dbump a (lin c w) ∂cube (m + 1) := by
  have hi : Integrable (fun w => bump a (lin c w) + c i * (w i - sn (w i)) * dbump a (lin c w))
      (cube (m + 1)) := (integrable_bump ha c).add (integrable_part a c i)
  rw [← integral_add (integrable_bump ha c) (integrable_part a c i),
    ContinuousModel.integral_cube_succ i hi]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [ContinuousModel.lin_insertNth, Fin.insertNth_apply_same]
  exact (unif_bump (hc i) ha _).symm

/-- The slice integrand. -/
noncomputable def sw (c : Fin N → ℝ) (a : ℝ) (w : Fin N → ℝ) : ℝ :=
  if |lin c w| ≤ a then a - sn (lin c w) * sig c w else 0

theorem bump_sum {a : ℝ} (ha : 0 ≤ a) {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 < c j) :
    (m + 2) * ∫ w, bump a (lin c w) ∂cube (m + 1)
        - ∑ i, ∫ u, bump a (lin (others c i) u) ∂cube m
      = ∫ w, sw c a w ∂cube (m + 1) := by
  have hpt : ∀ w, sw c a w
      = bump a (lin c w) - ∑ i, c i * (w i - sn (w i)) * dbump a (lin c w) := by
    intro w
    have h1 : ∑ i, c i * (w i - sn (w i)) * dbump a (lin c w)
        = (lin c w - sig c w) * dbump a (lin c w) := by
      rw [← Finset.sum_mul]
      congr 1
      simp only [sig, lin]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    unfold sw bump dbump
    by_cases h : |lin c w| ≤ a
    · rw [ite_eq_left h, ite_eq_left h, max_eq_left (by linarith)]
      linarith [ContinuousModel.mul_sn (lin c w)]
    · rw [ite_eq_right h, ite_eq_right h, max_eq_right (by linarith [not_le.1 h])]
      ring
  simp only [hpt]
  rw [integral_sub (integrable_bump ha c) (integrable_finsetSum _ fun i _ => integrable_part a c i),
    integral_finsetSum _ fun i _ => integrable_part a c i]
  simp only [bump_delete ha hc]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### The slice term -/

theorem measurable_sw (c : Fin N → ℝ) (a : ℝ) : Measurable (sw c a) := by
  unfold sw
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
    (ContinuousModel.measurable_lin c)) measurable_const) (((ContinuousModel.measurable_sn.comp
      (ContinuousModel.measurable_lin c)).mul (ContinuousModel.measurable_sig c)).const_sub a)
    measurable_const

theorem abs_sw_le (c : Fin N → ℝ) {a : ℝ} (ha : 0 < a) (w : Fin N → ℝ) :
    |sw c a w| ≤ a + ∑ j, |c j| := by
  unfold sw
  split_ifs
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_pos ha, abs_mul, ContinuousModel.abs_sn, one_mul]
    linarith [ContinuousModel.abs_sig_le c w]
  · rw [abs_zero]
    exact add_nonneg ha.le (Finset.sum_nonneg fun j _ => abs_nonneg _)

theorem sw_pt {β T R : ℝ} (hβ : 0 < β) (hy : T + R ≠ 0) :
    (if |(T + R) / 2| ≤ β then β - sn ((T + R) / 2) * T else 0)
      = (if |β * 1 + T - -R| ≤ β then β * 1 + T else 0)
        + (if |β * -1 + T - -R| ≤ β then -(β * -1 + T) else 0) := by
  rcases lt_or_gt_of_ne hy with h | h
  · have hs : sn ((T + R) / 2) = -1 := ContinuousModel.sn_of_neg (by linarith)
    have n2 : ¬|β * -1 + T - -R| ≤ β := fun h' => by linarith [(abs_le.1 h').1]
    rw [hs, ite_eq_right n2, add_zero]
    by_cases h1 : |(T + R) / 2| ≤ β
    · rw [ite_eq_left h1, ite_eq_left (abs_le.2 ⟨by linarith [(abs_le.1 h1).1], by linarith⟩)]
      ring
    · rw [ite_eq_right h1, ite_eq_right fun h' =>
        h1 (abs_le.2 ⟨by linarith [(abs_le.1 h').1], by linarith⟩)]
  · have hs : sn ((T + R) / 2) = 1 := ContinuousModel.sn_of_nonneg (by linarith)
    have n1 : ¬|β * 1 + T - -R| ≤ β := fun h' => by linarith [(abs_le.1 h').2]
    rw [hs, ite_eq_right n1, zero_add]
    by_cases h1 : |(T + R) / 2| ≤ β
    · rw [ite_eq_left h1, ite_eq_left (abs_le.2 ⟨by linarith, by linarith [(abs_le.1 h1).2]⟩)]
      ring
    · rw [ite_eq_right h1, ite_eq_right fun h' =>
        h1 (abs_le.2 ⟨by linarith, by linarith [(abs_le.1 h').2]⟩)]

theorem signed_dens (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) :
    ∫ w, sw (others b 0) (b 0) w ∂cube m
      = 4 * b 0 * avgSign fun e => e 0 * (lin b e * dens b (lin b e)) := by
  have hβ : 0 < b 0 := hb 0
  have hc : ∀ j, 0 < others b 0 j := fun j => hb _
  have hper : ∀ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) →
      ∫ u, sw (others b 0) (b 0) (fun j => (ε j + u j) / 2) ∂cube m
        = 2 * b 0 * (lin b (Fin.insertNth 0 1 ε) * dens b (lin b (Fin.insertNth 0 1 ε))
            + -(lin b (Fin.insertNth 0 (-1) ε) * dens b (lin b (Fin.insertNth 0 (-1) ε)))) := by
    intro ε he
    have hae : (fun u : Fin m → ℝ => sw (others b 0) (b 0) fun j => (ε j + u j) / 2)
        =ᵐ[cube m] fun u =>
          (if |b 0 * 1 + lin (others b 0) ε - -lin (others b 0) u| ≤ b 0 then
              b 0 * 1 + lin (others b 0) ε else 0)
            + (if |b 0 * -1 + lin (others b 0) ε - -lin (others b 0) u| ≤ b 0 then
              -(b 0 * -1 + lin (others b 0) ε) else 0) := by
      filter_upwards [ContinuousModel.ae_mem_cube m,
        ContinuousModel.ae_lin_ne hm hc (-(lin (others b 0) ε))] with u hu hne
      simp only [sw, ContinuousModel.lin_half, ContinuousModel.sig_half _ he hu]
      exact sw_pt hβ fun h => hne (by linarith)
    have hms : ∀ x : ℝ, MeasurableSet {u : Fin m → ℝ | |x - -lin (others b 0) u| ≤ b 0} :=
      fun x => measurableSet_le (continuous_abs.measurable.comp
        ((ContinuousModel.measurable_lin _).neg.const_sub x)) measurable_const
    have hi : ∀ x a : ℝ, Integrable
        (fun u : Fin m → ℝ => if |x - -lin (others b 0) u| ≤ b 0 then a else 0) (cube m) :=
      fun x a => ContinuousModel.integrable_of_bdd
        (Measurable.ite (hms x) measurable_const measurable_const)
        (C := |a|) fun u => by split_ifs <;> simp
    rw [integral_congr_ae hae, integral_add (hi _ _) (hi _ _),
      ContinuousModel.integral_ite_const _ (hms _), ContinuousModel.integral_ite_const _ (hms _),
      ContinuousModel.real_abs_sub_neg, ContinuousModel.real_abs_sub_neg]
    simp only [ContinuousModel.lin_insertNth, dens]
    field_simp
  rw [← ContinuousModel.avgSign_half m _ (measurable_sw _ _) _ (abs_sw_le _ hβ),
    ContinuousModel.avgSign_congr hper, ContinuousModel.avgSign_lin,
    ContinuousModel.avgSign_succ 0 (fun e => e 0 * (lin b e * dens b (lin b e)))]
  simp only [Fin.insertNth_apply_same, one_mul, neg_one_mul]
  ring

/-! ### Signs of the sum and of the position -/

theorem sn_pair {x z : ℝ} (h1 : z ≠ x) (h2 : z ≠ -x) :
    sn ((x + z) / 2) + sn ((x + -z) / 2) = if |z| < |x| then 2 * sn x else 0 := by
  have h1' : x + -z ≠ 0 := fun h => h1 (by linarith)
  have h2' : x + z ≠ 0 := fun h => h2 (by linarith)
  rcases lt_or_gt_of_ne h1' with h | h <;> rcases lt_or_gt_of_ne h2' with h' | h'
  · rw [ContinuousModel.sn_of_neg (by linarith : (x + z) / 2 < 0),
      ContinuousModel.sn_of_neg (by linarith : (x + -z) / 2 < 0),
      ContinuousModel.sn_of_neg (by linarith : x < 0), ite_eq_left]
    · norm_num
    · rw [abs_of_neg (by linarith : x < 0)]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [ContinuousModel.sn_of_nonneg (by linarith : 0 ≤ (x + z) / 2),
      ContinuousModel.sn_of_neg (by linarith : (x + -z) / 2 < 0), ite_eq_right]
    · norm_num
    · rw [not_lt, abs_of_pos (by linarith : 0 < z)]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [ContinuousModel.sn_of_neg (by linarith : (x + z) / 2 < 0),
      ContinuousModel.sn_of_nonneg (by linarith : 0 ≤ (x + -z) / 2), ite_eq_right]
    · norm_num
    · rw [not_lt, abs_of_neg (by linarith : z < 0)]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [ContinuousModel.sn_of_nonneg (by linarith : 0 ≤ (x + z) / 2),
      ContinuousModel.sn_of_nonneg (by linarith : 0 ≤ (x + -z) / 2),
      ContinuousModel.sn_of_nonneg (by linarith : 0 ≤ x), ite_eq_left]
    · norm_num
    · rw [abs_of_pos (by linarith : 0 < x)]
      exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The mean sign of `x + Z`. -/
theorem integral_sn_add {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) (x : ℝ) :
    ∫ u, sn ((x + lin b u) / 2) ∂cube (m + 1)
      = sn x * (cube (m + 1)).real {u | |lin b u| < |x|} := by
  have hm1 : Measurable fun u : Fin (m + 1) → ℝ => sn ((x + lin b u) / 2) :=
    ContinuousModel.measurable_sn.comp
      (((ContinuousModel.measurable_lin b).const_add x).div_const 2)
  have hm2 : Measurable fun u : Fin (m + 1) → ℝ => sn ((x + -lin b u) / 2) :=
    ContinuousModel.measurable_sn.comp
      (((ContinuousModel.measurable_lin b).neg.const_add x).div_const 2)
  have i1 : Integrable (fun u => sn ((x + lin b u) / 2)) (cube (m + 1)) :=
    ContinuousModel.integrable_of_bdd hm1 (C := 1) fun u => (ContinuousModel.abs_sn _).le
  have i2 : Integrable (fun u => sn ((x + -lin b u) / 2)) (cube (m + 1)) :=
    ContinuousModel.integrable_of_bdd hm2 (C := 1) fun u => (ContinuousModel.abs_sn _).le
  have hneg : ∫ u, sn ((x + -lin b u) / 2) ∂cube (m + 1)
      = ∫ u, sn ((x + lin b u) / 2) ∂cube (m + 1) := by
    rw [← integral_neg_eq_self (fun u => sn ((x + lin b u) / 2)) (cube (m + 1))]
    simp only [Key.lin_neg]
  have hms : MeasurableSet {u : Fin (m + 1) → ℝ | |lin b u| < |x|} :=
    measurableSet_lt (continuous_abs.measurable.comp (ContinuousModel.measurable_lin b))
      measurable_const
  have hsum : ∫ u, (sn ((x + lin b u) / 2) + sn ((x + -lin b u) / 2)) ∂cube (m + 1)
      = 2 * sn x * (cube (m + 1)).real {u | |lin b u| < |x|} := by
    rw [← ContinuousModel.integral_ite_const _ hms]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousModel.ae_lin_ne (by omega) hb x,
      ContinuousModel.ae_lin_ne (by omega) hb (-x)] with u h1 h2
    exact sn_pair h1 h2
  rw [integral_add i1 i2, hneg] at hsum
  linarith

/-- The mean of `e 0` times the sign of the position. -/
theorem signed_eq {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) :
    (avgSign fun e => e 0 * (sn (lin b e) * (cube (m + 1)).real {u | |lin b u| < |lin b e|}))
      = (∫ u, bump (b 0) (lin (others b 0) u) ∂cube m) / b 0 := by
  have hmeas : Measurable fun w : Fin (m + 1) → ℝ => sn (w 0) * sn (lin b w) :=
    (ContinuousModel.measurable_sn.comp (measurable_pi_apply 0)).mul
      (ContinuousModel.measurable_sn.comp (ContinuousModel.measurable_lin b))
  have hbd : ∀ w : Fin (m + 1) → ℝ, |sn (w 0) * sn (lin b w)| ≤ 1 := fun w => by
    rw [abs_mul, ContinuousModel.abs_sn, ContinuousModel.abs_sn, one_mul]
  have h1 : (avgSign fun e =>
        e 0 * (sn (lin b e) * (cube (m + 1)).real {u | |lin b u| < |lin b e|}))
      = ∫ w, sn (w 0) * sn (lin b w) ∂cube (m + 1) := by
    rw [← ContinuousModel.avgSign_half (m + 1) _ hmeas 1 hbd]
    refine ContinuousModel.avgSign_congr fun ε he => ?_
    rw [← integral_sn_add hb, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousModel.ae_mem_cube (m + 1)] with u hu
    rw [ContinuousModel.lin_half, ContinuousModel.sn_half (he 0) (hu 0).1 (hu 0).2]
  rw [h1, ContinuousModel.integral_cube_succ 0 (ContinuousModel.integrable_of_bdd hmeas hbd),
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [ContinuousModel.lin_insertNth, Fin.insertNth_apply_same]
  exact unif_sn_sn (hb 0) _

theorem real_abs_lt_eq {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) {s : ℝ} (hs : 0 ≤ s) :
    (cube (m + 1)).real {u | |lin b u| < s} = 1 - 2 * (cube (m + 1)).real {u | s < lin b u} := by
  have hl := ContinuousModel.measurable_lin b
  have m1 : MeasurableSet {u : Fin (m + 1) → ℝ | |lin b u| < s} :=
    measurableSet_lt (continuous_abs.measurable.comp hl) measurable_const
  have m2 : MeasurableSet {u : Fin (m + 1) → ℝ | s < lin b u} := measurableSet_lt measurable_const hl
  have m3 : MeasurableSet {u : Fin (m + 1) → ℝ | lin b u < -s} := measurableSet_lt hl measurable_const
  have hi : ∀ {p : (Fin (m + 1) → ℝ) → Prop} [DecidablePred p], MeasurableSet {u | p u} →
      Integrable (fun u => if p u then (1 : ℝ) else 0) (cube (m + 1)) := fun hp =>
    ContinuousModel.integrable_of_bdd (Measurable.ite hp measurable_const measurable_const) (C := 1)
      fun u => by split_ifs <;> simp
  have h : ∫ u, (((if |lin b u| < s then (1 : ℝ) else 0) + (if s < lin b u then (1 : ℝ) else 0))
      + (if lin b u < -s then (1 : ℝ) else 0)) ∂cube (m + 1) = 1 := by
    have h1 : ∫ _u : Fin (m + 1) → ℝ, (1 : ℝ) ∂cube (m + 1) = 1 := by simp
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousModel.ae_lin_ne (by omega) hb s,
      ContinuousModel.ae_lin_ne (by omega) hb (-s)] with u h1 h2
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · rcases lt_or_gt_of_ne h2 with h2 | h2
      · rw [ite_eq_right fun h => by linarith [(abs_lt.1 h).1], ite_eq_right (by linarith), ite_eq_left h2]
        norm_num
      · rw [ite_eq_left (abs_lt.2 ⟨h2, h1⟩), ite_eq_right (by linarith), ite_eq_right (by linarith)]
        norm_num
    · rw [ite_eq_right fun h => by linarith [(abs_lt.1 h).2], ite_eq_left h1, ite_eq_right (by linarith)]
      norm_num
  have h12 : Integrable (fun u => (if |lin b u| < s then (1 : ℝ) else 0)
      + (if s < lin b u then (1 : ℝ) else 0)) (cube (m + 1)) := (hi m1).add (hi m2)
  rw [integral_add h12 (hi m3), integral_add (hi m1) (hi m2),
    ← ContinuousModel.real_eq_integral _ m1, ← ContinuousModel.real_eq_integral _ m2,
    ← ContinuousModel.real_eq_integral _ m3, ContinuousModel.real_lt_neg] at h
  linarith

theorem Lam_eq {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) :
    Lam b = 1 - 2 * exceed b - (∫ u, bump (b 0) (lin (others b 0) u) ∂cube m) / b 0 := by
  have h1 : Lam b = avgSign fun e =>
      1 * (1 * 1 + (-2) * (cube (m + 1)).real {u | |lin b e| < lin b u})
        + (-1) * (e 0 * (sn (lin b e) * (cube (m + 1)).real {u | |lin b u| < |lin b e|})) := by
    unfold Lam
    refine ContinuousModel.avgSign_congr fun ε _ => ?_
    have := real_abs_lt_eq hb (abs_nonneg (lin b ε))
    linear_combination this
  rw [h1, Key.avgSign_add_mul, Key.avgSign_add_mul, signed_eq hb, Key.avgSign_const]
  unfold exceed
  ring

/-! ### The term `JJ` -/

theorem avgSign_neg (F : (Fin N → ℝ) → ℝ) : avgSign F = avgSign fun e => F fun j => -e j := by
  unfold avgSign
  congr 1
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.boolNot) _ _ fun e => ?_
  congr 1
  funext j
  cases h : e j <;> simp [sg, h]

theorem JJ_eq {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) :
    JJ b = 4 * avgSign (fun e => |lin b e| * dens b (lin b e))
      - 4 * avgSign fun e => e 0 * (lin b e * dens b (lin b e)) := by
  have h1 : avgSign (fun e => |b 0 * 1 + lin (others b 0) e| * dens b (b 0 * 1 + lin (others b 0) e))
      = avgSign fun e => 2 * (max (lin (others b 0) e - b 0) 0 * dens b (lin (others b 0) e - b 0))
        + (-1) * ((b 0 * -1 + lin (others b 0) e) * dens b (b 0 * -1 + lin (others b 0) e)) := by
    rw [avgSign_neg]
    refine ContinuousModel.avgSign_congr fun ε _ => ?_
    have e1 : lin (others b 0) (fun j => -ε j) = -lin (others b 0) ε := by
      simp [lin, Finset.sum_neg_distrib]
    rw [e1, show b 0 * 1 + -lin (others b 0) ε = -(lin (others b 0) ε - b 0) by ring, abs_neg,
      dens_neg hb, show b 0 * -1 + lin (others b 0) ε = lin (others b 0) ε - b 0 by ring]
    rcases le_total 0 (lin (others b 0) ε - b 0) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
  have h2 : avgSign (fun e => (b 0 * 1 + lin (others b 0) e) * dens b (b 0 * 1 + lin (others b 0) e))
      = (-1) * avgSign fun e =>
        (b 0 * -1 + lin (others b 0) e) * dens b (b 0 * -1 + lin (others b 0) e) := by
    rw [avgSign_neg, ← Key.avgSign_const_mul]
    refine ContinuousModel.avgSign_congr fun ε _ => ?_
    have e1 : lin (others b 0) (fun j => -ε j) = -lin (others b 0) ε := by
      simp [lin, Finset.sum_neg_distrib]
    rw [e1, show b 0 * 1 + -lin (others b 0) ε = -(b 0 * -1 + lin (others b 0) ε) by ring,
      dens_neg hb]
    ring
  have h3 : avgSign (fun e => |b 0 * -1 + lin (others b 0) e| * dens b (b 0 * -1 + lin (others b 0) e))
      = avgSign fun e => 2 * (max (lin (others b 0) e - b 0) 0 * dens b (lin (others b 0) e - b 0))
        + (-1) * ((b 0 * -1 + lin (others b 0) e) * dens b (b 0 * -1 + lin (others b 0) e)) := by
    refine ContinuousModel.avgSign_congr fun ε _ => ?_
    rw [show b 0 * -1 + lin (others b 0) ε = lin (others b 0) ε - b 0 by ring]
    rcases le_total 0 (lin (others b 0) ε - b 0) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
  rw [ContinuousModel.avgSign_succ 0 (fun e => |lin b e| * dens b (lin b e)),
    ContinuousModel.avgSign_succ 0 (fun e => e 0 * (lin b e * dens b (lin b e)))]
  simp only [ContinuousModel.lin_insertNth, Fin.insertNth_apply_same, one_mul]
  rw [Key.avgSign_const_mul, h1, h2, h3, Key.avgSign_add_mul]
  unfold JJ
  ring

theorem one_sub_qq {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) :
    (∫ u, bump (b 1) (lin (small b) u) ∂cube m) / b 1 = 1 - qq b := by
  have h1 := hb 1
  have hpt : ∀ z : ℝ, min (|z| / b 1) 1 = 1 - bump (b 1) z / b 1 := by
    intro z
    unfold bump
    rcases le_total |z| (b 1) with h | h
    · rw [min_eq_left ((div_le_one h1).2 h), max_eq_left (by linarith)]
      field_simp
      ring
    · rw [min_eq_right ((one_le_div h1).2 h), max_eq_right (by linarith)]
      simp
  unfold qq
  simp only [hpt]
  rw [integral_sub (integrable_const _) ((integrable_bump h1.le _).div_const _), integral_div]
  simp

end Deletion

open Deletion

/-- The deletion identity: `Fc b + ∑ i, (Lam b - Lam (others b i)) = 1 - qq b + JJ b`. The order of `b` is
not used; it is what gives `Lam`, `qq` and `JJ` their meaning. -/
theorem deletion {b : Fin (m + 2) → ℝ} (hb : Generic b) (_hanti : Antitone b) :
    Fc b + ((m + 2 : ℕ) * Lam b - ∑ i, Lam (others b i)) = 1 - qq b + JJ b := by
  have hpos := hb.1
  have h0 : 0 < b 0 := hpos 0
  have hFc := Fc_eq (Nat.succ_le_succ (Nat.zero_le m)) hb
  have hS := bump_sum h0.le (c := others b 0) fun j => hpos _
  rw [signed_dens (Nat.succ_le_succ (Nat.zero_le m)) hpos] at hS
  have hq := one_sub_qq hpos
  have e0 : Lam (others b 0) = 1 - 2 * exceed (others b 0) - (1 - qq b) := by
    rw [Lam_eq (b := others b 0) fun j => hpos _, ← hq]
    rfl
  have e1 : ∀ j : Fin (m + 1), Lam (others b j.succ) = 1 - 2 * exceed (others b j.succ)
      - (∫ u, bump (b 0) (lin (others (others b 0) j) u) ∂cube m) / b 0 := by
    intro j
    have h1 : others b j.succ 0 = b 0 := by simp [others]
    have h2 : others (others b j.succ) 0 = others (others b 0) j := by
      funext l
      simp [others]
    rw [Lam_eq (b := others b j.succ) fun j => hpos _, h1, h2]
  have hS' : (m + 2) * ((∫ w, bump (b 0) (lin (others b 0) w) ∂cube (m + 1)) / b 0)
      - (∑ j, ∫ u, bump (b 0) (lin (others (others b 0) j) u) ∂cube m) / b 0
      = 4 * avgSign fun e => e 0 * (lin b e * dens b (lin b e)) := by
    rw [mul_div_assoc', ← sub_div, hS]
    field_simp
  rw [Fin.sum_univ_succ] at hFc ⊢
  simp only [e1]
  rw [e0, Lam_eq hpos, JJ_eq hpos, hFc, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  linear_combination -hS'

theorem Lam_nonneg (b : Fin (m + 1) → ℝ) : 0 ≤ Lam b := by
  unfold Lam avgSign
  refine div_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg ?_ measureReal_nonneg) (by positivity)
  show 0 ≤ 1 - sg (e 0) * sn (lin b fun j => sg (e j))
  rcases ContinuousModel.sg_cases (e 0) with h | h <;>
    rcases ContinuousModel.sn_cases (lin b fun j => sg (e j)) with h' | h' <;> rw [h, h'] <;> norm_num

/-- `Lam` vanishes for a single magnitude. -/
theorem Lam_one {b : Fin 1 → ℝ} (hb : 0 < b 0) : Lam b = 0 := by
  have h : Lam b = avgSign fun _ : Fin 1 → ℝ => 0 := by
    unfold Lam
    refine ContinuousModel.avgSign_congr fun ε he => ?_
    have h1 : lin b ε = b 0 * ε 0 := by simp [lin]
    rcases he 0 with h | h
    · rw [h1, h, ContinuousModel.sn_of_nonneg (by linarith)]
      ring
    · rw [h1, h, ContinuousModel.sn_of_neg (by linarith)]
      ring
  rw [h, Key.avgSign_const]

theorem Generic.others {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1)) :
    Generic (others b i) := by
  refine ⟨fun j => hb.1 _, fun c hc h => ?_⟩
  refine hb.2 (i.insertNth 0 c) (fun h0 => hc ?_) ?_
  · funext j
    have := congrFun h0 (i.succAbove j)
    simpa using this
  · rw [Fin.sum_univ_succAbove _ i]
    simpa [Shepp.others] using h

theorem antitone_others {b : Fin (m + 1) → ℝ} (hb : Antitone b) (i : Fin (m + 1)) :
    Antitone (others b i) := hb.comp_monotone (Fin.strictMono_succAbove i).monotone

/-- The bound for random times from the main inequality, by induction. -/
theorem bound_of_main (E : ∀ N, (Fin N → ℝ) → ℝ)
    (h1 : ∀ b : Fin 1 → ℝ, E 1 b = 0)
    (hrec : ∀ m, 1 ≤ m → ∀ b : Fin (m + 1) → ℝ, Generic b →
      E (m + 1) b = (∑ i, E m (others b i)) / (m + 1) + Fc b / (2 * (m + 1)))
    (hmain : ∀ m, ∀ b : Fin (m + 2) → ℝ, Generic b → Antitone b →
      Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b) :
    ∀ m, ∀ b : Fin (m + 1) → ℝ, Generic b → Antitone b →
      2 * E (m + 1) b + 9 / 19 * Lam b ≤ harm m := by
  intro m
  induction m with
  | zero =>
    intro b hb _
    rw [h1, Lam_one (hb.1 0)]
    simp [harm]
  | succ m ih =>
    intro b hb ha
    have hr := hrec (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) b hb
    have hd := deletion hb ha
    have hM := hmain m b hb ha
    have hs : ∑ i, (2 * E (m + 1) (others b i) + 9 / 19 * Lam (others b i))
        ≤ ∑ _i : Fin (m + 2), harm m :=
      Finset.sum_le_sum fun i _ => ih _ (hb.others i) (antitone_others ha i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hh : harm (m + 1) = harm m + 1 / ((m : ℝ) + 2) := by
      unfold harm
      rw [Finset.sum_range_succ]
    have hk : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hr' : ((m : ℝ) + 2) * (2 * E (m + 1 + 1) b)
        = 2 * ∑ i, E (m + 1) (others b i) + Fc b := by
      rw [hr]
      push_cast
      have : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
    push_cast at hs hd
    rw [hh]
    refine le_of_mul_le_mul_left ?_ hk
    have e2 : ((m : ℝ) + 2) * (harm m + 1 / ((m : ℝ) + 2)) = (m + 2) * harm m + 1 := by
      field_simp
    rw [e2]
    linarith

/-- The main inequality for two magnitudes. -/
theorem main_two {b : Fin 2 → ℝ} (hb : Generic b) (hanti : Antitone b) :
    Fc b + 9 / 10 * JJ b ≤ 1 + 9 / 10 * qq b := by
  have h0 : 0 < b 0 := hb.1 0
  have h1 : 0 < b 1 := hb.1 1
  have hle : b 1 ≤ b 0 := hanti (by simp)
  have hlt : b 1 < b 0 := by
    refine lt_of_le_of_ne hle fun h => hb.2 ![1, -1] (fun h' => ?_) ?_
    · have := congrFun h' 0
      simp at this
    · simp [Fin.sum_univ_two, h]
  have l0 : ∀ ε : Fin 1 → ℝ, lin (others b 0) ε = b 1 * ε 0 := fun ε => by simp [lin, others]
  have l1 : ∀ ε : Fin 1 → ℝ, lin (others b 1) ε = b 0 * ε 0 := fun ε => by
    simp [lin, others, Fin.succAbove]
  have hFc : Fc b = 1 := by
    have h : Fc b = ∑ i, avgSign fun e =>
        if |lin (others b i) e| < b i then PC (fun j => others b i j * e j) else 0 := rfl
    have t0 : (avgSign fun e =>
        if |lin (others b 0) e| < b 0 then PC (fun j => others b 0 j * e j) else 0)
        = avgSign fun _ : Fin 1 → ℝ => 1 := by
      refine ContinuousModel.avgSign_congr fun ε he => ?_
      have ha : |ε 0| = 1 := by rcases he 0 with h | h <;> rw [h] <;> simp
      rw [l0, ite_eq_left (by rw [abs_mul, ha, abs_of_pos h1, mul_one]; exact hlt)]
      have hae : {u : Fin 1 → ℝ | |lin (fun j => others b 0 j * ε j) u|
          < |∑ j, others b 0 j * ε j|} =ᵐ[cube 1] Set.univ := by
        refine Filter.eventuallyEqSet_univ.2 ?_
        filter_upwards [ContinuousModel.ae_mem_cube 1, Key.ae_cube_ne 1 (-1)] with u hu hu'
        have h3 : |u 0| < 1 := abs_lt.2 ⟨lt_of_le_of_ne (hu 0).1 (hu' 0).symm, (hu 0).2⟩
        have e1 : lin (fun j => others b 0 j * ε j) u = b 1 * ε 0 * u 0 := by simp [lin, others]
        have e2 : ∑ j, others b 0 j * ε j = b 1 * ε 0 := l0 ε
        show |lin (fun j => others b 0 j * ε j) u| < |∑ j, others b 0 j * ε j|
        rw [e1, e2, abs_mul, abs_mul, ha, abs_of_pos h1]
        nlinarith
      unfold PC
      rw [measureReal_congr hae]
      simp
    have t1 : (avgSign fun e =>
        if |lin (others b 1) e| < b 1 then PC (fun j => others b 1 j * e j) else 0)
        = avgSign fun _ : Fin 1 → ℝ => 0 := by
      refine ContinuousModel.avgSign_congr fun ε he => ?_
      have ha : |ε 0| = 1 := by rcases he 0 with h | h <;> rw [h] <;> simp
      rw [l1, ite_eq_right (by rw [abs_mul, ha, abs_of_pos h0, mul_one]; exact not_lt.2 hle)]
    rw [h, Fin.sum_univ_two, t0, t1, Key.avgSign_const, Key.avgSign_const, add_zero]
  have hJ : JJ b = 0 := by
    have h : (avgSign fun e => max (lin (others b 0) e - b 0) 0 * dens b (lin (others b 0) e - b 0))
        = avgSign fun _ : Fin 1 → ℝ => 0 := by
      refine ContinuousModel.avgSign_congr fun ε he => ?_
      have ha : lin (others b 0) ε - b 0 ≤ 0 := by
        rw [l0]
        rcases he 0 with h | h <;> rw [h] <;> linarith
      rw [max_eq_right ha, zero_mul]
    unfold JJ
    rw [h, Key.avgSign_const, mul_zero]
  have hq : qq b = 0 := by simp [qq, lin]
  rw [hFc, hJ, hq]

end Shepp

