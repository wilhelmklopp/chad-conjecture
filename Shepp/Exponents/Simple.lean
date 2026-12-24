import Shepp.Exponents.Assemble

/-!
# Random exponents: simple zeros, and measurability of their number

Let `f t x = ∑ j, c j * x ^ t j` with `c j ≠ 0` and independent exponents `t j`, uniform on `[0, 1]`.

* Almost surely all positive zeros of `f t` are simple (`ae_simple_roots`): if the other exponents are
  fixed, a double zero at `x ≠ 1` makes the first exponent a critical value of
  `x ↦ log (-h x / c 0) / log x`, `h` the sum of the other terms, and critical values are a null set.
* The number of positive zeros is a measurable function of `t` (`measurable_encard_roots`), so the integral
  in `expectedRoots` is the integral of a measurable function.
* The mean number of zeros counted with multiplicity is `expectedRoots` (`expectedRootsMult_eq`).
-/

open MeasureTheory Finset Filter Topology

namespace Shepp

variable {N : ℕ}

/-! ### The function and its derivative -/

theorem hasDerivAt_powSum (c t : Fin N → ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => ∑ j, c j * x ^ t j) (∑ j, c j * (t j * x ^ (t j - 1))) x :=
  HasDerivAt.fun_sum fun _ _ => (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _

theorem analyticAt_powSum (c t : Fin N → ℝ) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun x : ℝ => ∑ j, c j * x ^ t j) x := by
  refine Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_
  have h : AnalyticAt ℝ (fun x : ℝ => Real.exp (Real.log x * t j)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (Real.rpow_def_of_pos hy _).symm

/-! ### Measurability -/

/-- If `G` is a closed condition on compact intervals of positive numbers, then the parameters `t` for which
some positive point of an interval satisfies `G` form a measurable set. -/
theorem measurableSet_exists_mem_Icc {G : (Fin N → ℝ) → ℝ → Prop}
    (hG : ∀ p r : ℝ, 0 < p → IsClosed {z : (Fin N → ℝ) × Set.Icc p r | G z.1 z.2}) (p r : ℝ) :
    MeasurableSet {t | ∃ x ∈ Set.Icc p r, 0 < x ∧ G t x} := by
  have h : {t | ∃ x ∈ Set.Icc p r, 0 < x ∧ G t x}
      = ⋃ n : ℕ, Prod.fst '' {z : (Fin N → ℝ) × Set.Icc (max p (1 / ((n : ℝ) + 1))) r | G z.1 z.2} := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨x, hx, h0, hGx⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
      exact ⟨n, ⟨t, ⟨x, max_le hx.1 hn.le, hx.2⟩⟩, hGx, rfl⟩
    · rintro ⟨n, ⟨t', x⟩, hGx, rfl⟩
      exact ⟨x, ⟨(le_max_left _ _).trans x.2.1, x.2.2⟩,
        Nat.one_div_pos_of_nat.trans_le ((le_max_right _ _).trans x.2.1), hGx⟩
  rw [h]
  exact .iUnion fun n => (isClosedMap_fst_of_compactSpace _
    (hG _ _ (lt_max_of_lt_right Nat.one_div_pos_of_nat))).measurableSet

theorem isClosed_powSum_eq_zero (c : Fin N → ℝ) {p r : ℝ} (hp : 0 < p) :
    IsClosed {z : (Fin N → ℝ) × Set.Icc p r | ∑ j, c j * (z.2 : ℝ) ^ z.1 j = 0} :=
  isClosed_eq (continuous_finsetSum _ fun j _ => continuous_const.mul <|
    Continuous.rpow (by fun_prop) (by fun_prop) fun z => Or.inl (hp.trans_le z.2.2.1).ne') continuous_const

theorem isClosed_powSum_deriv_eq_zero (c : Fin N → ℝ) {p r : ℝ} (hp : 0 < p) :
    IsClosed {z : (Fin N → ℝ) × Set.Icc p r | ∑ j, c j * (z.1 j * (z.2 : ℝ) ^ (z.1 j - 1)) = 0} := by
  refine isClosed_eq (continuous_finsetSum _ fun j _ => continuous_const.mul <| Continuous.mul ?_ <|
    Continuous.rpow ?_ ?_ fun z => Or.inl (hp.trans_le z.2.2.1).ne') continuous_const <;> fun_prop

/-- A set of reals has at least `m` elements iff it meets `m` pairwise disjoint compact intervals with
rational endpoints. The set may be infinite. -/
theorem le_encard_iff_exists_rat_Icc (S : Set ℝ) (m : ℕ) :
    (m : ℕ∞) ≤ S.encard ↔ ∃ p r : Fin m → ℚ,
      (Pairwise fun i j => Disjoint (Set.Icc (p i : ℝ) (r i)) (Set.Icc (p j : ℝ) (r j))) ∧
        ∀ i, ∃ x ∈ Set.Icc (p i : ℝ) (r i), x ∈ S := by
  constructor
  · intro hm
    obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq hm
    have hfin : T.Finite := Set.finite_of_encard_eq_coe hT
    have hle : m ≤ T.ncard := by
      have := hfin.cast_ncard_eq.trans hT
      exact (Nat.cast_injective this).ge
    obtain ⟨p, r, hdisj, hx⟩ := (le_ncard_iff_exists_rat_Icc hfin m).1 hle
    exact ⟨p, r, hdisj, fun i => (hx i).imp fun x h => ⟨h.1, hTS h.2⟩⟩
  · rintro ⟨p, r, hdisj, hx⟩
    choose x hxI hxS using hx
    have hfin : (Set.range x).Finite := Set.finite_range x
    have h1 := (le_ncard_iff_exists_rat_Icc hfin m).2 ⟨p, r, hdisj, fun i => ⟨x i, hxI i, i, rfl⟩⟩
    calc (m : ℕ∞) ≤ ((Set.range x).ncard : ℕ∞) := Nat.cast_le.2 h1
      _ = (Set.range x).encard := hfin.cast_ncard_eq
      _ ≤ S.encard := Set.encard_le_encard (Set.range_subset_iff.2 hxS)

/-- A function with values in `ℕ∞` is measurable if all sets where it is at least `m` are. -/
theorem measurable_toENNReal_of_le {α : Type*} [MeasurableSpace α] {g : α → ℕ∞}
    (hg : ∀ m : ℕ, MeasurableSet {a | (m : ℕ∞) ≤ g a}) : Measurable fun a => (g a : ENNReal) := by
  classical
  have h : (fun a => (g a : ENNReal)) = fun a => ⨆ m : ℕ, if (m : ℕ∞) ≤ g a then (m : ENNReal) else 0 := by
    funext a
    refine le_antisymm ?_ (iSup_le fun m => ?_)
    · generalize g a = k
      cases k with
      | top => simp [ENNReal.iSup_natCast]
      | coe k => exact le_iSup_of_le k (by simp)
    · split_ifs with h
      · exact ENat.natCast_le_toENNReal.2 h
      · exact zero_le
  rw [h]
  exact .iSup fun m => Measurable.ite (hg m) measurable_const measurable_const

/-- The number of positive zeros is a measurable function of the exponents. -/
theorem measurable_encard_roots {N : ℕ} (c : Fin N → ℝ) :
    Measurable fun t : Fin N → ℝ => ({x ∈ Set.Ioi (0 : ℝ) | ∑ j, c j * x ^ t j = 0}.encard : ENNReal) := by
  refine measurable_toENNReal_of_le fun m => ?_
  simp only [le_encard_iff_exists_rat_Icc]
  have h : {t : Fin N → ℝ | ∃ p r : Fin m → ℚ,
      (Pairwise fun i j => Disjoint (Set.Icc (p i : ℝ) (r i)) (Set.Icc (p j : ℝ) (r j))) ∧
        ∀ i, ∃ x ∈ Set.Icc (p i : ℝ) (r i), x ∈ {x ∈ Set.Ioi (0 : ℝ) | ∑ j, c j * x ^ t j = 0}}
      = ⋃ (p : Fin m → ℚ) (r : Fin m → ℚ) (_ : Pairwise fun i j =>
        Disjoint (Set.Icc (p i : ℝ) (r i)) (Set.Icc (p j : ℝ) (r j))),
        ⋂ i, {t | ∃ x ∈ Set.Icc (p i : ℝ) (r i), 0 < x ∧ ∑ j, c j * x ^ t j = 0} := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, exists_prop, Set.mem_Ioi]
  rw [h]
  exact .iUnion fun p => .iUnion fun r => .iUnion fun _ => .iInter fun i =>
    measurableSet_exists_mem_Icc (G := fun t x => ∑ j, c j * x ^ t j = 0)
      (fun _ _ hp => isClosed_powSum_eq_zero c hp) _ _

/-- The exponents for which there is a positive double zero form a measurable set. -/
theorem measurableSet_double (c : Fin N → ℝ) : MeasurableSet {t : Fin N → ℝ | ∃ x : ℝ, 0 < x ∧
    ∑ j, c j * x ^ t j = 0 ∧ ∑ j, c j * (t j * x ^ (t j - 1)) = 0} := by
  have h : {t : Fin N → ℝ | ∃ x : ℝ, 0 < x ∧
      ∑ j, c j * x ^ t j = 0 ∧ ∑ j, c j * (t j * x ^ (t j - 1)) = 0}
      = ⋃ n : ℕ, {t | ∃ x ∈ Set.Icc (0 : ℝ) n, 0 < x ∧
        (∑ j, c j * x ^ t j = 0 ∧ ∑ j, c j * (t j * x ^ (t j - 1)) = 0)} := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, h0, hx⟩
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, x, ⟨h0.le, hn⟩, h0, hx⟩
    · rintro ⟨n, x, -, h0, hx⟩
      exact ⟨x, h0, hx⟩
  rw [h]
  exact .iUnion fun n => measurableSet_exists_mem_Icc
    (G := fun t x => ∑ j, c j * x ^ t j = 0 ∧ ∑ j, c j * (t j * x ^ (t j - 1)) = 0)
    (fun _ _ hp => (isClosed_powSum_eq_zero c hp).inter (isClosed_powSum_deriv_eq_zero c hp)) _ _

/-! ### Simple zeros -/

/-- The critical values of a real function are a null set (Sard in dimension one). -/
theorem volume_critical_values (φ : ℝ → ℝ) : volume (φ '' {x | HasDerivAt φ 0 x}) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ => ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))
    (fun x hx => (HasDerivAt.hasFDerivAt hx).hasFDerivWithinAt) fun x _ => ?_
  exact ContinuousLinearMap.det_toSpanSingleton _

/-- With all exponents but one fixed, only a null set of values of this one allows a double zero. -/
theorem volume_double {m : ℕ} {a : ℝ} (ha : a ≠ 0) (c y : Fin m → ℝ) :
    volume {s : ℝ | ∃ x : ℝ, 0 < x ∧ a * x ^ s + ∑ j, c j * x ^ y j = 0 ∧
      a * (s * x ^ (s - 1)) + ∑ j, c j * (y j * x ^ (y j - 1)) = 0} = 0 := by
  set h : ℝ → ℝ := fun x => ∑ j, c j * x ^ y j with hh
  set h' : ℝ → ℝ := fun x => ∑ j, c j * (y j * x ^ (y j - 1)) with hh'
  set φ : ℝ → ℝ := fun x => Real.log (-h x / a) / Real.log x with hφ
  refine measure_mono_null (t := φ '' {x | HasDerivAt φ 0 x} ∪ {-h' 1 / a}) ?_
    (measure_union_null (volume_critical_values φ) Real.volume_singleton)
  rintro s ⟨x, hx, h1, h2⟩
  change a * x ^ s + h x = 0 at h1
  change a * (s * x ^ (s - 1)) + h' x = 0 at h2
  rcases eq_or_ne x 1 with rfl | hx1
  · right
    rw [Real.one_rpow, mul_one] at h2
    rw [Set.mem_singleton_iff, eq_div_iff ha]
    linarith
  left
  have hL : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  have hpos : 0 < x ^ s := Real.rpow_pos_of_pos hx s
  have e1 : -h x / a = x ^ s := by rw [div_eq_iff ha]; linarith
  have e2 : -h' x / a = s * (x ^ s / x) := by
    rw [← Real.rpow_sub_one hx.ne', div_eq_iff ha]; linarith
  have hd : HasDerivAt h (h' x) x := hasDerivAt_powSum c y hx
  refine ⟨x, ?_, ?_⟩
  · have h3 := ((hd.neg.div_const a).log (by rw [Pi.neg_apply, e1]; exact hpos.ne')).div
      (Real.hasDerivAt_log hx.ne') hL
    refine HasDerivAt.congr_deriv h3 ?_
    simp only [Pi.neg_apply]
    rw [e1, e2, Real.log_rpow hx]
    have := hpos.ne'
    have := hx.ne'
    field_simp
    ring
  · change Real.log (-h x / a) / Real.log x = s
    rw [e1, Real.log_rpow hx, mul_div_cancel_right₀ _ hL]

/-- Almost surely all positive zeros are simple. -/
theorem ae_simple_roots {N : ℕ} {c : Fin N → ℝ} (hN : 1 ≤ N) (hc : ∀ j, c j ≠ 0) :
    ∀ᵐ t ∂(Measure.pi fun _ : Fin N => unitLaw), ∀ x : ℝ, 0 < x → ∑ j, c j * x ^ t j = 0 →
      deriv (fun x : ℝ => ∑ j, c j * x ^ t j) x ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  set B : Set (Fin (m + 1) → ℝ) := {t | ∃ x : ℝ, 0 < x ∧
    ∑ j, c j * x ^ t j = 0 ∧ ∑ j, c j * (t j * x ^ (t j - 1)) = 0} with hB
  have hBm : MeasurableSet B := measurableSet_double c
  suffices h : (Measure.pi fun _ : Fin (m + 1) => unitLaw) B = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with t ht x hx h0 h1
    exact ht ⟨x, hx, h0, (hasDerivAt_powSum c t hx).deriv ▸ h1⟩
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitLaw) 0).symm
  rw [← hmp.measure_preimage hBm.nullMeasurableSet, Measure.prod_apply_symm (hmp.measurable hBm)]
  refine (lintegral_congr fun y => ?_).trans lintegral_zero
  refine Measure.absolutelyContinuous_of_le Measure.restrict_le_self ?_
  refine measure_mono_null ?_ (volume_double (hc 0) (fun j => c j.succ) y)
  rintro s ⟨x, hx, h1, h2⟩
  rw [Fin.sum_univ_succ] at h1 h2
  exact ⟨x, hx, h1, h2⟩

/-! ### Zeros with multiplicity -/

/-- The mean number of zeros in `(0, ∞)` of `∑ ε j * a j * x ^ t j`, counted with multiplicity: every zero
counts with its order, and a point near which the function vanishes identically counts as `∞`. -/
noncomputable def expectedRootsMult (a : Fin N → ℝ) : ENNReal :=
  (∑ e : Fin N → Bool, ∫⁻ t, ∑' x : Set.Ioi (0 : ℝ),
    (analyticOrderAt (fun x : ℝ => ∑ j, sg (e j) * a j * x ^ t j) (x : ℝ) : ENNReal)
    ∂(Measure.pi fun _ : Fin N => unitLaw)) / 2 ^ N

/-- If all positive zeros are simple, the sum of the orders is the number of zeros. -/
theorem tsum_order_of_simple {c t : Fin N → ℝ} (h : ∀ x : ℝ, 0 < x → ∑ j, c j * x ^ t j = 0 →
      deriv (fun x : ℝ => ∑ j, c j * x ^ t j) x ≠ 0) :
    ∑' x : Set.Ioi (0 : ℝ), (analyticOrderAt (fun x : ℝ => ∑ j, c j * x ^ t j) (x : ℝ) : ENNReal)
      = ({x ∈ Set.Ioi (0 : ℝ) | ∑ j, c j * x ^ t j = 0}.encard : ENNReal) := by
  classical
  rw [← ENNReal.tsum_set_one,
    tsum_subtype (Set.Ioi (0 : ℝ))
      fun x => (analyticOrderAt (fun x : ℝ => ∑ j, c j * x ^ t j) x : ENNReal),
    tsum_subtype {x ∈ Set.Ioi (0 : ℝ) | ∑ j, c j * x ^ t j = 0} fun _ => (1 : ENNReal)]
  refine tsum_congr fun x => ?_
  by_cases hx : 0 < x
  · have ha := analyticAt_powSum c t hx
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 hx)]
    by_cases h0 : ∑ j, c j * x ^ t j = 0
    · rw [Set.indicator_of_mem (show x ∈ {x ∈ Set.Ioi (0 : ℝ) | ∑ j, c j * x ^ t j = 0} from ⟨hx, h0⟩),
        ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 (h x hx h0), ENat.toENNReal_one]
    · rw [Set.indicator_of_notMem
          (fun h' : x ∈ {x ∈ Set.Ioi (0 : ℝ) | ∑ j, c j * x ^ t j = 0} => h0 h'.2),
        ha.analyticOrderAt_eq_zero.2 h0,
        ENat.toENNReal_zero]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
      fun h' : x ∈ {x ∈ Set.Ioi (0 : ℝ) | ∑ j, c j * x ^ t j = 0} => hx h'.1]

/-- Almost surely the number of positive zeros with multiplicity is the number of different ones. This holds
also for `N = 0`, where both are infinite. -/
theorem ae_tsum_order_eq {c : Fin N → ℝ} (hc : ∀ j, c j ≠ 0) :
    ∀ᵐ t ∂(Measure.pi fun _ : Fin N => unitLaw),
      ∑' x : Set.Ioi (0 : ℝ), (analyticOrderAt (fun x : ℝ => ∑ j, c j * x ^ t j) (x : ℝ) : ENNReal)
        = ({x ∈ Set.Ioi (0 : ℝ) | ∑ j, c j * x ^ t j = 0}.encard : ENNReal) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ae_of_all _ fun t => ?_
    have h1 : {x ∈ Set.Ioi (0 : ℝ) | ∑ j, c j * x ^ t j = 0} = Set.Ioi 0 := by
      ext x; simp
    rw [h1, (Set.Ioi_infinite (0 : ℝ)).encard_eq, ENat.toENNReal_top]
    refine _root_.tsum_eq_top_of_eq_top ⟨⟨1, Set.mem_Ioi.2 one_pos⟩, ?_⟩
    rw [ENat.toENNReal_eq_top, analyticOrderAt_eq_top]
    exact Eventually.of_forall fun x => by simp
  · exact (ae_simple_roots hN hc).mono fun t ht => tsum_order_of_simple ht

/-- The number of positive zeros with multiplicity is an almost everywhere measurable function of the
exponents. -/
theorem aemeasurable_tsum_order {c : Fin N → ℝ} (hc : ∀ j, c j ≠ 0) :
    AEMeasurable (fun t : Fin N → ℝ => ∑' x : Set.Ioi (0 : ℝ),
      (analyticOrderAt (fun x : ℝ => ∑ j, c j * x ^ t j) (x : ℝ) : ENNReal))
      (Measure.pi fun _ : Fin N => unitLaw) :=
  (measurable_encard_roots c).aemeasurable.congr ((ae_tsum_order_eq hc).mono fun _ h => h.symm)

/-- **The mean number of positive zeros is the same with and without multiplicity.** -/
theorem expectedRootsMult_eq {a : Fin N → ℝ} (ha : ∀ j, 0 < a j) :
    expectedRootsMult a = expectedRoots a := by
  refine congrArg (fun x : ENNReal => x / 2 ^ N) (sum_congr rfl fun e _ => lintegral_congr_ae ?_)
  refine ae_tsum_order_eq fun j => mul_ne_zero ?_ (ha j).ne'
  rcases ContinuousModel.sg_cases (e j) with h | h <;> rw [h] <;> norm_num

end Shepp
