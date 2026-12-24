import Shepp.Exponents.Crossings
import Shepp.Ceiling.Descartes

/-!
# Zeros of the random function and changes of side of the path

`∑ ε j * b j * x ^ t j` is `u ^ 2` times the Laplace transform of the path at `u = -log x`. By Rolle's
theorem it has at most as many zeros in `(0, 1)` as the path has changes of side.
-/

open MeasureTheory Finset Filter Topology

namespace Shepp

open ContinuousModel (sn sig)

variable {N : ℕ}

namespace Laplace

/-- `exp (-u t) X t` is integrable on `(0, ∞)` for all `u > 0`. -/
def Lc (X : ℝ → ℝ) : Prop := ∀ u : ℝ, 0 < u → IntegrableOn (fun t => Real.exp (-(u * t)) * X t) (Set.Ioi 0)

/-- The Laplace transform. -/
noncomputable def lap (X : ℝ → ℝ) (u : ℝ) : ℝ := ∫ t in Set.Ioi 0, Real.exp (-(u * t)) * X t

theorem Lc.mul {X : ℝ → ℝ} (h : Lc X) (a : ℝ) : Lc fun t => (a - t) * X t := by
  intro u hu
  have h1 := (h (u / 2) (half_pos hu)).bdd_mul (f := fun t => (a - t) * Real.exp (-(u / 2 * t)))
    (c := |a| + 2 / u) (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  · refine h1.congr (ae_of_all _ fun t => ?_)
    have : Real.exp (-(u * t)) = Real.exp (-(u / 2 * t)) * Real.exp (-(u / 2 * t)) := by
      rw [← Real.exp_add]; ring_nf
    simp only [this]
    ring
  · have ht : 0 < t := ht
    have e0 := Real.exp_pos (-(u / 2 * t))
    have e1 : Real.exp (-(u / 2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_pos hu ht; linarith)
    have e2 : t * Real.exp (-(u / 2 * t)) ≤ 2 / u := by
      have h3 := Real.add_one_le_exp (u / 2 * t)
      have h4 : Real.exp (u / 2 * t) * Real.exp (-(u / 2 * t)) = 1 := by
        rw [← Real.exp_add]; simp
      rw [le_div_iff₀ hu]
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos e0]
    calc |a - t| * Real.exp (-(u / 2 * t)) ≤ (|a| + t) * Real.exp (-(u / 2 * t)) := by
          refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) e0.le
          rw [abs_of_pos ht]
      _ = |a| * Real.exp (-(u / 2 * t)) + t * Real.exp (-(u / 2 * t)) := by ring
      _ ≤ |a| + 2 / u := add_le_add (mul_le_of_le_one_right (abs_nonneg a) e1) e2

theorem Lc.hasDerivAt {X : ℝ → ℝ} (h : Lc X) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (lap X) (lap (fun t => (0 - t) * X t) u) u := by
  have hu2 := half_pos hu
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioi (u / 2))
    (F := fun v t => Real.exp (-(v * t)) * X t)
    (F' := fun v t => Real.exp (-(v * t)) * ((0 - t) * X t))
    (bound := fun t => ‖Real.exp (-(u / 2 * t)) * ((0 - t) * X t)‖) (Ioi_mem_nhds (by linarith))
    ?_ (h u hu) ((h.mul 0) u hu).aestronglyMeasurable ?_ ((h.mul 0) (u / 2) hu2).norm ?_).2
  · filter_upwards [Ioi_mem_nhds hu] with v hv using (h v hv).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht v hv => ?_
    have ht : 0 < t := ht
    have hv : u / 2 < v := hv
    rw [norm_mul (Real.exp (-(v * t))), norm_mul (Real.exp (-(u / 2 * t)))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, Real.exp_le_exp]
    have := mul_lt_mul_of_pos_right hv ht
    linarith
  · refine ae_of_all _ fun t v _ => ?_
    have h1 : HasDerivAt (fun v : ℝ => -(v * t)) (-(1 * t)) v := ((hasDerivAt_id v).mul_const t).neg
    exact (h1.exp.mul_const (X t)).congr_deriv (by ring)

theorem Lc.lap_sub {X : ℝ → ℝ} (h : Lc X) (a : ℝ) {u : ℝ} (hu : 0 < u) :
    lap (fun t => (a - t) * X t) u = a * lap X u + lap (fun t => (0 - t) * X t) u := by
  unfold lap
  rw [← integral_const_mul, ← integral_add ((h u hu).const_mul a) ((h.mul 0) u hu)]
  exact integral_congr_ae (ae_of_all _ fun t => by ring)

/-- The derivative of `exp (a u) * lap X u`, written in the variable `x = exp (-u)`. -/
theorem Lc.hasDerivAt_log {X : ℝ → ℝ} (h : Lc X) (a : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => Real.exp (-Real.log x * a) * lap X (-Real.log x))
      (Real.exp (-Real.log x * a) * lap (fun t => (a - t) * X t) (-Real.log x) * (-x⁻¹)) x := by
  have hu : 0 < -Real.log x := neg_pos.2 (Real.log_neg hx.1 hx.2)
  have h1 := (((hasDerivAt_id (-Real.log x)).mul_const a).exp).mul (h.hasDerivAt hu)
  have h2 := h1.comp x (Real.hasDerivAt_log hx.1.ne').neg
  refine h2.congr_deriv ?_
  rw [h.lap_sub a hu]
  simp only [id]
  ring

/-- **Descartes' rule for the Laplace transform**: if the signs of `X` are given by `(-1) ^ g t` for a
monotone `g ≤ s`, there are at most `s` zeros. -/
theorem card_zeros_le (s : ℕ) : ∀ X : ℝ → ℝ, Lc X → 0 < volume (Function.support X ∩ Set.Ioi 0) →
    ∀ ε : ℝ, ε ≠ 0 → ∀ g : ℝ → ℕ, Monotone g → (∀ t, g t ≤ s) →
    (∀ t, 0 < t → 0 ≤ ε * (-1) ^ g t * X t) →
    ∀ T : Finset ℝ, (∀ x ∈ T, x ∈ Set.Ioo (0 : ℝ) 1 ∧ lap X (-Real.log x) = 0) → #T ≤ s := by
  have base : ∀ X : ℝ → ℝ, Lc X → 0 < volume (Function.support X ∩ Set.Ioi 0) →
      ∀ ε : ℝ, ε ≠ 0 → ∀ g : ℝ → ℕ, (∀ t, 0 < t → g t = 0) →
      (∀ t, 0 < t → 0 ≤ ε * (-1) ^ g t * X t) →
      ∀ T : Finset ℝ, (∀ x ∈ T, x ∈ Set.Ioo (0 : ℝ) 1 ∧ lap X (-Real.log x) = 0) → #T = 0 := by
    intro X hX hv ε hε g hg hs T hT
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx1, hx2⟩ := hT x hx
    have hu : 0 < -Real.log x := neg_pos.2 (Real.log_neg hx1.1 hx1.2)
    have h0 : 0 < ∫ t in Set.Ioi 0, ε * (Real.exp (-(-Real.log x * t)) * X t) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae _ ((hX _ hu).const_mul ε)]
      · refine hv.trans_eq (congrArg volume ?_)
        ext t
        simp [hε, Real.exp_ne_zero]
      · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
        have h1 := hs t ht
        rw [hg t ht, pow_zero, mul_one] at h1
        have h2 := mul_nonneg (Real.exp_pos (-(-Real.log x * t))).le h1
        exact h2.trans_eq (by ring)
    rw [integral_const_mul] at h0
    unfold lap at hx2
    rw [hx2, mul_zero] at h0
    exact lt_irrefl _ h0
  induction s with
  | zero =>
    intro X hX hv ε hε g _ hg hs T hT
    exact (base X hX hv ε hε g (fun t _ => Nat.le_zero.1 (hg t)) hs T hT).le
  | succ s ih =>
    intro X hX hv ε hε g hmono hg hs T hT
    by_cases H : ∃ t, 0 < t ∧ 1 ≤ g t
    swap
    · push Not at H
      exact (base X hX hv ε hε g (fun t ht => Nat.lt_one_iff.1 (H t ht)) hs T hT).le.trans
        (Nat.zero_le _)
    set a : ℝ := sInf {t | 0 < t ∧ 1 ≤ g t} with ha
    have hbdd : BddBelow {t | 0 < t ∧ 1 ≤ g t} := ⟨0, fun t ht => ht.1.le⟩
    have hlt : ∀ t, 0 < t → t < a → g t = 0 := fun t h0 h1 => by
      by_contra hc
      exact notMem_of_lt_csInf h1 hbdd ⟨h0, Nat.one_le_iff_ne_zero.2 hc⟩
    have hgt : ∀ t, a < t → 1 ≤ g t := fun t h1 => by
      obtain ⟨t', h2, h3⟩ := exists_lt_of_csInf_lt (s := {t | 0 < t ∧ 1 ≤ g t}) H h1
      exact h2.2.trans (hmono h3.le)
    obtain ⟨T', h1, -, h3⟩ := Descartes.rolle_card (fun x hx => hX.hasDerivAt_log a hx) T
      fun x hx => ⟨(hT x hx).1, by simp only [(hT x hx).2, mul_zero]⟩
    refine h3.trans (Nat.succ_le_succ (ih _ (hX.mul a) ?_ ε hε (fun t => g t - 1)
      (fun i j hij => Nat.sub_le_sub_right (hmono hij) 1) (fun t => ?_) (fun t ht => ?_) T' ?_))
    · have e : Function.support (fun t => (a - t) * X t) ∩ Set.Ioi 0
          = (Function.support X ∩ Set.Ioi 0) \ {a} := by
        ext t
        simp only [Set.mem_inter_iff, Function.mem_support, mul_ne_zero_iff, sub_ne_zero, Set.mem_sdiff,
          Set.mem_singleton_iff, ne_eq, eq_comm (a := t) (b := a)]
        tauto
      rwa [e, measure_sdiff_null Real.volume_singleton]
    · have := hg t
      show g t - 1 ≤ s
      omega
    · have hst := hs t ht
      show 0 ≤ ε * (-1) ^ (g t - 1) * ((a - t) * X t)
      rcases lt_trichotomy t a with hta | hta | hta
      · rw [hlt t ht hta] at hst ⊢
        exact (mul_nonneg hst (sub_pos.2 hta).le).trans_eq (by simp only [Nat.zero_sub]; ring)
      · simp [hta]
      · obtain ⟨j, hj⟩ : ∃ j, g t = j + 1 := ⟨g t - 1, by have := hgt t hta; omega⟩
        rw [hj] at hst ⊢
        refine (mul_nonneg hst (sub_pos.2 hta).le).trans_eq ?_
        rw [Nat.add_sub_cancel]
        ring
    · intro x hx
      obtain ⟨hx1, hx2⟩ := h1 x hx
      refine ⟨hx1, ?_⟩
      rcases mul_eq_zero.1 hx2 with h | h
      · exact (mul_eq_zero.1 h).resolve_left (Real.exp_ne_zero _)
      · exact absurd h (neg_ne_zero.2 (inv_ne_zero hx1.1.ne'))

/-! ### The transform of the path -/

theorem lc_ramp {τ : ℝ} (hτ : 0 ≤ τ) : Lc fun t => max (t - τ) 0 := by
  intro u hu
  have h1 : Lc fun _ => 1 := fun u hu => by
    simpa only [mul_one, neg_mul] using exp_neg_integrableOn_Ioi 0 hu
  refine ((h1.mul 0) u hu).norm.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  have ht : 0 < t := ht
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_right (t - τ) 0), mul_one, zero_sub, abs_neg,
    abs_of_pos ht]
  exact max_le (by linarith) ht.le

theorem lap_ramp {τ : ℝ} (hτ : 0 ≤ τ) {u : ℝ} (hu : 0 < u) :
    lap (fun t => max (t - τ) 0) u = Real.exp (-u) ^ τ / u ^ 2 := by
  have h0 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(u * t)) * max (t - 0) 0 = 1 / u ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := u) two_pos hu
    rw [Real.Gamma_two, mul_one, Real.rpow_two, div_pow, one_pow] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    simp only [sub_zero, max_eq_left ht.le]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  have hz : ∀ σ : ℝ, 0 ≤ σ → ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(u * t)) * max (t - σ) 0
      = ∫ t, Real.exp (-(u * t)) * max (t - σ) 0 := fun σ hσ =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      have ht : t ≤ 0 := not_lt.1 ht
      rw [max_eq_right (by linarith), mul_zero]
  rw [hz 0 le_rfl] at h0
  unfold lap
  rw [hz τ hτ, ← integral_add_right_eq_self _ τ, ← Real.exp_mul, div_eq_mul_one_div, ← h0,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [add_sub_cancel_right, sub_zero]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem lap_path {b w : Fin N → ℝ} (hw : ∀ j, |w j| ≤ 1) :
    Lc (path b w) ∧ ∀ u, 0 < u → lap (path b w) u = expSum b w (Real.exp (-u)) / u ^ 2 := by
  have e : ∀ u t, Real.exp (-(u * t)) * path b w t
      = ∑ j, b j * sn (w j) * (Real.exp (-(u * t)) * max (t - (1 - |w j|)) 0) := fun u t => by
    rw [path, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hI : ∀ u, 0 < u → ∀ j, IntegrableOn
      (fun t => b j * sn (w j) * (Real.exp (-(u * t)) * max (t - (1 - |w j|)) 0)) (Set.Ioi 0) :=
    fun u hu j => (lc_ramp (sub_nonneg.2 (hw j)) u hu).const_mul _
  constructor
  · intro u hu
    simp only [e]
    exact integrable_finsetSum _ fun j _ => hI u hu j
  · intro u hu
    unfold lap expSum
    simp only [e]
    rw [integral_finsetSum _ fun j _ => hI u hu j, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have h := lap_ramp (sub_nonneg.2 (hw j)) hu
    unfold lap at h
    rw [integral_const_mul, h, mul_div_assoc]

/-! ### The signs of a function with finitely many changes of side -/

theorem exists_signs {X : ℝ → ℝ} {s : ℕ} (hs : ∀ k, Alternates X (Set.Ioi 0) k → k ≤ s) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∃ g : ℝ → ℕ, Monotone g ∧ (∀ t, g t ≤ s) ∧
      ∀ t, 0 < t → 0 ≤ ε * (-1) ^ g t * X t := by
  obtain ⟨ε, hε, hfirst⟩ : ∃ ε : ℝ, ε * ε = 1 ∧
      ∀ t, 0 < t → X t ≠ 0 → ∃ t' ∈ Set.Ioc 0 t, 0 < ε * X t' := by
    by_contra! H
    obtain ⟨t1, p1, n1, h1⟩ := H 1 (by norm_num)
    obtain ⟨t2, p2, n2, h2⟩ := H (-1) (by norm_num)
    rcases le_total t1 t2 with h | h
    · have a1 := h1 t1 ⟨p1, le_rfl⟩
      have a2 := h2 t1 ⟨p1, h⟩
      exact n1 (by linarith)
    · have a1 := h1 t2 ⟨p2, h⟩
      have a2 := h2 t2 ⟨p2, le_rfl⟩
      exact n2 (by linarith)
  set S : ℝ → Set ℕ := fun t => {k | ∃ r : Fin (k + 1) → ℝ, StrictMono r ∧ (∀ i, r i ∈ Set.Ioc 0 t) ∧
    ∀ i : Fin (k + 1), 0 < ε * (-1) ^ (i : ℕ) * X (r i)} with hS
  have hSs : ∀ t, ∀ k ∈ S t, k ≤ s := by
    rintro t k ⟨r, h1, h2, h3⟩
    refine hs k ⟨r, h1, fun i => (h2 i).1, fun i => ?_⟩
    have h := mul_pos (h3 i.castSucc) (h3 i.succ)
    rw [Fin.val_castSucc, Fin.val_succ, pow_succ] at h
    have e : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; norm_num
    have e' : ε * (-1) ^ (i : ℕ) * X (r i.castSucc) * (ε * ((-1) ^ (i : ℕ) * -1) * X (r i.succ))
        = -((ε * ε) * ((-1) ^ (i : ℕ) * (-1) ^ (i : ℕ)) * (X (r i.castSucc) * X (r i.succ))) := by ring
    rw [e', e, hε] at h
    linarith
  have hB : ∀ t, BddAbove (S t) := fun t => ⟨s, hSs t⟩
  refine ⟨ε, fun h => by simp [h] at hε, fun t => sSup (S t), fun t t' htt => ?_, fun t => ?_,
    fun t ht => ?_⟩
  · rcases (S t).eq_empty_or_nonempty with h | h
    · simp [h]
    · refine csSup_le_csSup (hB t') h ?_
      rintro k ⟨r, h1, h2, h3⟩
      exact ⟨r, h1, fun i => ⟨(h2 i).1, (h2 i).2.trans htt⟩, h3⟩
  · rcases (S t).eq_empty_or_nonempty with h | h
    · simp [h]
    · exact csSup_le h (hSs t)
  · by_cases hX : X t = 0
    · simp [hX]
    have hne : (S t).Nonempty := by
      obtain ⟨t', h1, h2⟩ := hfirst t ht hX
      exact ⟨0, fun _ => t', Subsingleton.strictMono (α := Fin 1) _, fun _ => h1,
        fun i => by
          have h0 : (i : ℕ) = 0 := by have := i.is_lt; omega
          simpa [h0] using h2⟩
    obtain ⟨r, h1, h2, h3⟩ := Nat.sSup_mem hne (hB t)
    show 0 ≤ ε * (-1) ^ sSup (S t) * X t
    have hle : sSup (S t) + 1 ∈ S t → False := fun h => by have := le_csSup (hB t) h; omega
    generalize sSup (S t) = k at *
    by_contra! hc
    have hl := h3 (Fin.last k)
    rw [Fin.val_last] at hl
    have hlt : r (Fin.last k) < t := (h2 _).2.lt_of_ne fun h => by rw [h] at hl; linarith
    refine hle ⟨Fin.snoc (α := fun _ => ℝ) r t, Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_,
      fun i => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        exact hlt
      · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact h1 Fin.castSucc_lt_succ
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        exact ⟨ht, le_rfl⟩
      · rw [Fin.snoc_castSucc]
        exact h2 j
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, Fin.val_last, pow_succ]
        linarith
      · rw [Fin.snoc_castSucc, Fin.val_castSucc]
        exact h3 j

/-- Right after the first kick the path is not `0`. -/
theorem volume_support_path (hN : 1 ≤ N) {b w : Fin N → ℝ} (hb : ∀ j, 0 < b j) (hw : ∀ j, |w j| ≤ 1)
    (hd : ∀ i j, i ≠ j → |w i| ≠ |w j|) :
    0 < volume (Function.support (path b w) ∩ Set.Ioi 0) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset (Fin N)) (fun j => |w j|) univ_nonempty
  have hd' : ∀ᶠ d in 𝓝[>] (1 - |w i|), ∀ j, j ≠ i → d < 1 - |w j| := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun d h => absurd hj h
    · have h1 : 1 - |w i| < 1 - |w j| := by
        have := (hi j (mem_univ _)).lt_of_ne (hd j i hj)
        linarith
      exact ((eventually_lt_nhds h1).filter_mono nhdsWithin_le_nhds).mono fun d hd _ => hd
  obtain ⟨d, h1, h2⟩ := (hd'.and self_mem_nhdsWithin).exists
  have h2 : 1 - |w i| < d := h2
  have hsub : Set.Ioo (1 - |w i|) d ⊆ Function.support (path b w) ∩ Set.Ioi 0 := by
    intro t ht
    refine ⟨?_, (sub_nonneg.2 (hw i)).trans_lt ht.1⟩
    have e : path b w t = b i * sn (w i) * (t - (1 - |w i|)) := by
      unfold path
      rw [sum_eq_single i]
      · rw [max_eq_left (by linarith [ht.1])]
      · intro j _ hj
        rw [max_eq_right (by linarith [h1 j hj, ht.2]), mul_zero]
      · simp
    rw [Function.mem_support, e]
    refine mul_ne_zero (mul_ne_zero (hb i).ne' ?_) (by linarith [ht.1])
    rcases ContinuousModel.sn_cases (w i) with h | h <;> rw [h] <;> norm_num
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (by linarith)

end Laplace

/-- The random function has at most as many zeros in `(0, 1)` as the path has changes of side. -/
theorem roots_le (hN : 1 ≤ N) {b w : Fin N → ℝ} (hb : ∀ j, 0 < b j) (hw : ∀ j, |w j| ≤ 1)
    (hd : ∀ i j, i ≠ j → |w i| ≠ |w j|) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | expSum b w x = 0}.encard ≤ (crossings (path b w) (Set.Ioi 0) : ℕ∞) := by
  by_contra! hc
  obtain ⟨T, hT, hcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hc)
  have hfin : T.Finite := Set.finite_of_encard_eq_coe (k := crossings (path b w) (Set.Ioi 0) + 1)
    (by rw [hcard]; push_cast; rfl)
  obtain ⟨T, rfl⟩ := hfin.exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at hcard
  have hcard : #T = crossings (path b w) (Set.Ioi 0) + 1 := by exact_mod_cast hcard
  obtain ⟨ε, hε, g, g1, g2, g3⟩ := Laplace.exists_signs fun k (hk : Alternates (path b w) _ k) =>
    le_crossings hk
  obtain ⟨hL, hE⟩ := Laplace.lap_path (b := b) hw
  have := Laplace.card_zeros_le _ (path b w) hL (Laplace.volume_support_path hN hb hw hd) ε hε g g1 g2
    g3 T fun x hx => by
      obtain ⟨hx1, hx2⟩ := hT hx
      refine ⟨hx1, ?_⟩
      rw [hE _ (neg_pos.2 (Real.log_neg hx1.1 hx1.2)), neg_neg, Real.exp_log hx1.1, hx2, zero_div]
  omega

/-- Almost every point of the cube satisfies the conditions of `roots_le`. -/
theorem ae_distinct (N : ℕ) : ∀ᵐ w ∂cube N,
    (∀ j, |w j| ≤ 1) ∧ (∀ j, w j ≠ 0) ∧ ∀ i j, i ≠ j → |w i| ≠ |w j| := by
  refine (Slice.ae_cube N).and (Eventually.and (ae_all_iff.2 fun j => ?_) ?_)
  · have h : ∀ᵐ x ∂unif, x ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.1 (unif_absolutelyContinuous Real.volume_singleton)
    exact (measurePreserving_eval (fun _ : Fin N => unif) j).quasiMeasurePreserving.ae h
  · refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact ae_of_all _ fun w h => absurd hij h
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.is_lt; omega⟩
    have h0 : cube (n + 1) {w | |w i| = |w j|} = 0 := by
      have ht : Tendsto (fun δ : ℝ => ENNReal.ofReal (2 * δ)) (𝓝[>] 0) (𝓝 0) :=
        ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds
      refine nonpos_iff_eq_zero.1 (ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun δ hδ => ?_))
      refine (measure_mono fun w hw => ?_).trans (prob_close hij hδ)
      have hw : |w i| = |w j| := hw
      simpa [hw] using hδ
    exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun w hw _ => hw

/-! ### Arbitrary magnitudes

We move the magnitudes a little in a direction `g` and back. Strict alternation survives. If the final
velocity is `0`, exactly one of the two moves adds a change of side at a late time. -/

theorem lin_move (b g u : Fin N → ℝ) (δ : ℝ) :
    lin (fun j => b j + δ * g j) u = lin b u + δ * lin g u := by
  unfold lin
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem path_move (b g w : Fin N → ℝ) (δ r : ℝ) :
    path (fun j => b j + δ * g j) w r = path b w r + δ * path g w r := by
  unfold path
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- After time `1` the velocity is constant. -/
theorem path_tail (b w : Fin N → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    path b w r = lin b w + (r - 1) * sig b w := by
  unfold path sig lin
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h0 := abs_nonneg (w j)
  have h1 := ContinuousModel.mul_sn (w j)
  rw [max_eq_left (by linarith)]
  show b j * sn (w j) * (r - (1 - |w j|)) = b j * w j + (r - 1) * (b j * sn (w j))
  rcases ContinuousModel.sn_cases (w j) with h | h <;> rw [h] at h1 ⊢ <;> rw [← h1] <;> ring

theorem eventually_alternates (b g w : Fin N → ℝ) {s : ℕ} {r : Fin (s + 1) → ℝ}
    (h : ∀ i : Fin s, path b w (r i.castSucc) * path b w (r i.succ) < 0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i : Fin s, path (fun j => b j + δ * g j) w (r i.castSucc)
      * path (fun j => b j + δ * g j) w (r i.succ) < 0 := by
  simp only [path_move]
  exact eventually_all.2 fun i =>
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).eventually_lt_const (h i)

theorem eventually_crossings (b g w : Fin N → ℝ) : ∀ᶠ δ in 𝓝 (0 : ℝ),
    crossings (path b w) (Set.Ioi 0) ≤ crossings (path (fun j => b j + δ * g j) w) (Set.Ioi 0) := by
  obtain ⟨r, h1, h2, h3⟩ := alternates_crossings (b := b) (w := w)
    (alternates_zero ⟨1, Set.mem_Ioi.2 one_pos⟩)
  exact (eventually_alternates b g w h3).mono fun δ h => le_crossings ⟨r, h1, h2, h⟩

/-- If the final velocity is `0`, there is a longest alternation that ends on the final side. -/
theorem exists_last {b w : Fin N → ℝ} (hS : sig b w = 0) (hl : lin b w ≠ 0) :
    ∃ r : Fin (crossings (path b w) (Set.Ioi 0) + 1) → ℝ, StrictMono r ∧ (∀ i, r i ∈ Set.Ioi 0) ∧
      (∀ i : Fin (crossings (path b w) (Set.Ioi 0)),
        path b w (r i.castSucc) * path b w (r i.succ) < 0) ∧
      0 < path b w (r (Fin.last _)) * lin b w := by
  have hA := alternates_crossings (b := b) (w := w) (alternates_zero ⟨1, Set.mem_Ioi.2 one_pos⟩)
  have hmax : ¬ Alternates (path b w) (Set.Ioi 0) (crossings (path b w) (Set.Ioi 0) + 1) := fun h =>
    absurd (le_crossings h) (by omega)
  have htail : ∀ r, 1 ≤ r → path b w r = lin b w := fun r hr => by
    rw [path_tail b w hr, hS, mul_zero, add_zero]
  generalize crossings (path b w) (Set.Ioi 0) = s at *
  obtain ⟨r, h1, h2, h3⟩ := hA
  rcases lt_trichotomy (path b w (r (Fin.last s)) * lin b w) 0 with h | h | h
  · refine absurd (alternates_snoc h1 h2 h3 (R := max (r (Fin.last s)) 1 + 1) ?_ ?_ ?_) hmax
    · linarith [le_max_left (r (Fin.last s)) 1]
    · exact Set.mem_Ioi.2 (by linarith [le_max_right (r (Fin.last s)) 1])
    · have h5 := htail (max (r (Fin.last s)) 1 + 1) (by linarith [le_max_right (r (Fin.last s)) 1])
      rwa [h5]
  · have h0 := (mul_eq_zero.1 h).resolve_right hl
    rcases s with _ | k
    · refine ⟨fun _ => 1, Subsingleton.strictMono (α := Fin 1) _, fun _ => Set.mem_Ioi.2 one_pos,
        fun i => i.elim0, ?_⟩
      simp only [htail 1 le_rfl]
      exact mul_self_pos.2 hl
    · have := h3 (Fin.last k)
      rw [Fin.succ_last, h0, mul_zero] at this
      exact absurd this (lt_irrefl _)
  · exact ⟨r, h1, h2, h3, h⟩

/-- One more change of side at a late time. -/
theorem eventually_extra {b w : Fin N → ℝ} (g : Fin N → ℝ) (hS : sig b w = 0) (hl : lin b w ≠ 0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), δ * (sig g w * lin b w) < 0 → crossings (path b w) (Set.Ioi 0) + 1
      ≤ crossings (path (fun j => b j + δ * g j) w) (Set.Ioi 0) := by
  obtain ⟨r, h1, h2, h3, h4⟩ := exists_last hS hl
  have e : ∀ᶠ δ in 𝓝 (0 : ℝ),
      0 < path (fun j => b j + δ * g j) w (r (Fin.last _)) * lin b w := by
    simp only [path_move]
    exact (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).eventually_const_lt h4
  filter_upwards [eventually_alternates b g w h3, e] with δ e1 e2 hδ
  set c := δ * (sig g w * lin b w) with hc
  set P := lin (fun j => b j + δ * g j) w * lin b w with hP
  set ρ := max (r (Fin.last _)) 1 with hρ
  have hq0 : 0 ≤ |P| / -c := div_nonneg (abs_nonneg _) (neg_nonneg.2 hδ.le)
  have hq : |P| / -c * -c = |P| := div_mul_cancel₀ _ (neg_ne_zero.2 hδ.ne)
  generalize |P| / -c = q at *
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ2 : r (Fin.last _) ≤ ρ := le_max_left _ _
  have hR : path (fun j => b j + δ * g j) w (ρ + 1 + q) * lin b w < 0 := by
    have hs : sig (fun j => b j + δ * g j) w = δ * sig g w := by
      have : sig (fun j => b j + δ * g j) w = sig b w + δ * sig g w := lin_move b g _ δ
      rw [this, hS, zero_add]
    have e3 : path (fun j => b j + δ * g j) w (ρ + 1 + q) * lin b w = P + (ρ + q) * c := by
      rw [path_tail _ _ (by linarith), hs, hP, hc]
      ring
    have h5 : ρ * c ≤ 1 * c := mul_le_mul_of_nonpos_right hρ1 hδ.le
    rw [e3]
    linarith [le_abs_self P]
  refine le_crossings (alternates_snoc h1 h2 e1 (R := ρ + 1 + q) (by linarith)
    (Set.mem_Ioi.2 (by linarith)) ?_)
  by_contra! h6
  nlinarith [mul_neg_of_pos_of_neg e2 hR, mul_nonneg h6 (sq_nonneg (lin b w))]

theorem eventually_two {b w : Fin N → ℝ} (g : Fin N → ℝ) (hl : lin b w ≠ 0) (hg : sig g w ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      2 * (crossings (path b w) (Set.Ioi 0) : ℝ) + (if sig b w = 0 then 1 else 0)
        ≤ crossings (path (fun j => b j + δ * g j) w) (Set.Ioi 0)
          + crossings (path (fun j => b j + -δ * g j) w) (Set.Ioi 0) := by
  have hn : Tendsto (fun δ : ℝ => -δ) (𝓝 0) (𝓝 0) := continuous_neg.tendsto' 0 0 neg_zero
  have a1 := (eventually_crossings b g w).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have a2 := (hn.eventually (eventually_crossings b g w)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  by_cases hS : sig b w = 0
  · have b1 := (eventually_extra g hS hl).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have b2 := (hn.eventually (eventually_extra g hS hl)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [a1, a2, b1, b2, self_mem_nhdsWithin] with δ c1 c2 d1 d2 hδ
    have hδ : 0 < δ := hδ
    simp only [hS, ite_true]
    norm_cast
    rcases lt_or_gt_of_ne (mul_ne_zero hg hl) with h | h
    · have := d1 (mul_neg_of_pos_of_neg hδ h)
      omega
    · have := d2 (mul_neg_of_neg_of_pos (neg_lt_zero.2 hδ) h)
      omega
  · filter_upwards [a1, a2] with δ c1 c2
    simp only [hS, ite_false, add_zero]
    norm_cast
    omega

/-- A direction without integer relations. -/
theorem exists_direction (N : ℕ) :
    ∃ g : Fin N → ℝ, ∀ c : Fin N → ℤ, c ≠ 0 → ∑ j, (c j : ℝ) * g j ≠ 0 := by
  have h : ∀ c : {c : Fin N → ℤ // c ≠ 0},
      ∀ᵐ g : Fin N → ℝ, ∑ j, (c.1 j : ℝ) * g j ≠ 0 := by
    rintro ⟨c, hc⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
    set L : (Fin N → ℝ) →ₗ[ℝ] ℝ := ∑ j, (c j : ℝ) • LinearMap.proj j with hL
    have hLa : ∀ g, L g = ∑ j, (c j : ℝ) * g j := fun g => by simp [hL]
    have h0 : volume (LinearMap.ker L : Set (Fin N → ℝ)) = 0 := by
      refine Measure.addHaar_submodule _ _ fun htop => ?_
      have h1 : L (Pi.single k 1) = 0 := LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
      rw [hLa, sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]) (by simp),
        Pi.single_eq_same, mul_one] at h1
      exact hk (by exact_mod_cast h1)
    refine (measure_eq_zero_iff_ae_notMem.1 h0).mono fun g hg h2 => hg ?_
    exact LinearMap.mem_ker.2 ((hLa g).trans h2)
  obtain ⟨g, hg⟩ := (ae_all_iff.2 h).exists
  exact ⟨g, fun c hc => hg ⟨c, hc⟩⟩

theorem exists_moves {b g : Fin N → ℝ} (hb : ∀ j, 0 < b j)
    (hg : ∀ c : Fin N → ℤ, c ≠ 0 → ∑ j, (c j : ℝ) * g j ≠ 0) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) ∧
      ∀ n, Generic (fun j => b j + δ n * g j) ∧ Generic (fun j => b j + -δ n * g j) := by
  set D : Set ℝ := ⋃ c : {c : Fin N → ℤ // c ≠ 0},
    {δ | ∑ j, (c.1 j : ℝ) * (b j + δ * g j) = 0} with hD
  have hDc : D.Countable := Set.countable_iUnion fun c => Set.Subsingleton.countable fun x hx y hy => by
    have e : ∀ δ, ∑ j, (c.1 j : ℝ) * (b j + δ * g j)
        = ∑ j, (c.1 j : ℝ) * b j + δ * ∑ j, (c.1 j : ℝ) * g j := fun δ => by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have hx : ∑ j, (c.1 j : ℝ) * (b j + x * g j) = 0 := hx
    have hy : ∑ j, (c.1 j : ℝ) * (b j + y * g j) = 0 := hy
    rw [e] at hx hy
    exact mul_right_cancel₀ (hg c.1 c.2) (by linarith)
  have hDn : ((fun x : ℝ => -x) ⁻¹' D).Countable := hDc.preimage neg_injective
  have hfreq : ∃ᶠ δ in 𝓝[>] (0 : ℝ), δ ∉ D ∧ -δ ∉ D := by
    refine frequently_iff.2 fun {U} hU => ?_
    obtain ⟨a, ha, haU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
    obtain ⟨x, hx, hxa⟩ := ((hDc.union hDn).dense_compl ℝ).exists_between (Set.mem_Ioi.1 ha)
    exact ⟨x, haU hxa, fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, 0 < b j + δ * g j ∧ 0 < b j + -δ * g j := by
    refine Eventually.filter_mono nhdsWithin_le_nhds (eventually_all.2 fun j => ?_)
    exact ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).eventually_const_lt (hb j)).and
      ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).eventually_const_lt (hb j))
  obtain ⟨δ, h1, h2⟩ := exists_seq_forall_of_frequently (hfreq.and_eventually hpos)
  refine ⟨δ, h1, fun n => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := h2 n
  exact ⟨⟨fun j => (h5 j).1, fun c hc h => h3 (Set.mem_iUnion.2 ⟨⟨c, hc⟩, h⟩)⟩,
    ⟨fun j => (h5 j).2, fun c hc h => h4 (Set.mem_iUnion.2 ⟨⟨c, hc⟩, h⟩)⟩⟩

/-- A bound for generic magnitudes holds for all magnitudes, with the probability that the final
velocity is `0` as an additional term. -/
theorem le_of_generic (hN : 1 ≤ N) {b : Fin N → ℝ} (hb : ∀ j, 0 < b j) {C : ℝ}
    (hC : ∀ b' : Fin N → ℝ, Generic b' → 2 * meanCross b' ≤ C) :
    2 * meanCross b + (cube N).real {w | sig b w = 0} ≤ C := by
  obtain ⟨g, hg⟩ := exists_direction N
  obtain ⟨δ, hδ, hgen⟩ := exists_moves hb hg
  have hgs : ∀ w, sig g w ≠ 0 := fun w => by
    have hc : ∀ j, ((if sn (w j) = 1 then 1 else -1 : ℤ) : ℝ) = sn (w j) := fun j => by
      rcases ContinuousModel.sn_cases (w j) with h | h <;> rw [h] <;> norm_num
    have h := hg (fun j => if sn (w j) = 1 then 1 else -1) (fun h => by
      have := congrFun h ⟨0, hN⟩
      simp only [Pi.zero_apply] at this
      split_ifs at this
      simp at this)
    simp only [hc] at h
    unfold sig lin
    simpa only [mul_comm] using h
  have hZ : MeasurableSet {w | sig b w = 0} :=
    measurableSet_eq_fun (ContinuousModel.measurable_sig b) measurable_const
  set f : (Fin N → ℝ) → ℝ := fun w =>
    2 * (crossings (path b w) (Set.Ioi 0) : ℝ) + (if sig b w = 0 then 1 else 0) with hf
  set F : ℕ → (Fin N → ℝ) → ℝ := fun n w =>
    crossings (path (fun j => b j + δ n * g j) w) (Set.Ioi 0)
      + crossings (path (fun j => b j + -δ n * g j) w) (Set.Ioi 0) with hF
  have hi : Measurable fun w => if sig b w = 0 then (1 : ℝ) else 0 :=
    Measurable.ite hZ measurable_const measurable_const
  have hii : Integrable (fun w => if sig b w = 0 then (1 : ℝ) else 0) (cube N) :=
    ContinuousModel.integrable_of_bdd hi (C := 1) fun w => by split_ifs <;> simp
  have hfm : Measurable f := ((measurable_crossings b).const_mul 2).add hi
  have hFm : ∀ n, Measurable (F n) := fun n => (measurable_crossings _).add (measurable_crossings _)
  have hf0 : ∀ w, 0 ≤ f w := fun w => by
    simp only [hf]
    split_ifs <;> positivity
  have hfb : ∀ w, f w ≤ 2 * (2 * N + 1) + 1 := fun w => by
    have h1 := (le_abs_self _).trans (abs_crossings_le b w (Set.Ioi 0))
    simp only [hf]
    split_ifs <;> linarith
  have hF0 : ∀ n w, 0 ≤ F n w := fun n w => by simp only [hF]; positivity
  have hlim : Tendsto (fun n => ∫ w, min (f w) (F n w) ∂cube N) atTop (𝓝 (∫ w, f w ∂cube N)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * (2 * N + 1) + 1)
      (fun n => (hfm.min (hFm n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun w => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf0 w) (hF0 n w))]
      exact (min_le_left _ _).trans (hfb w)
    · filter_upwards [ContinuousModel.ae_lin_ne hN hb 0] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδ.eventually (eventually_two g hw (hgs w))] with n hn
      exact (min_eq_left hn).symm
  have hle : ∫ w, f w ∂cube N ≤ C := by
    refine le_of_tendsto' hlim fun n => ?_
    have hI := (integrable_crossings fun j => b j + δ n * g j).add
      (integrable_crossings fun j => b j + -δ n * g j)
    have h1 : ∫ w, min (f w) (F n w) ∂cube N ≤ ∫ w, F n w ∂cube N :=
      integral_mono_of_nonneg (ae_of_all _ fun w => le_min (hf0 w) (hF0 n w)) hI
        (ae_of_all _ fun w => min_le_right _ _)
    have h2 : ∫ w, F n w ∂cube N = meanCross (fun j => b j + δ n * g j)
        + meanCross (fun j => b j + -δ n * g j) :=
      integral_add (integrable_crossings _) (integrable_crossings _)
    linarith [hC _ (hgen n).1, hC _ (hgen n).2]
  have he : ∫ w, f w ∂cube N = 2 * meanCross b + (cube N).real {w | sig b w = 0} := by
    rw [ContinuousModel.real_eq_integral _ hZ, meanCross, ← integral_const_mul]
    exact integral_add ((integrable_crossings b).const_mul 2) hii
  exact he ▸ hle

/-! ### All positive zeros

The reflection `t j ↦ 1 - t j` is `w j ↦ sn (w j) - w j`. It preserves the uniform law and exchanges the
zeros in `(0, 1)` and in `(1, ∞)`. -/

/-- The reflection of the times. -/
noncomputable def refl (w : Fin N → ℝ) : Fin N → ℝ := fun j => sn (w j) - w j

theorem measurePreserving_refl_one : MeasurePreserving (fun t => sn t - t) unif unif := by
  have hm : Measurable fun t => sn t - t := ContinuousModel.measurable_sn.sub measurable_id
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  have hae : ∀ᵐ x ∂unif, -1 ≤ x ∧ x < 1 := by
    have ha : ∀ᵐ x ∂unif, x ∈ Set.Icc (-1 : ℝ) 1 :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
    have hb : ∀ᵐ x ∂unif, x ∉ ({1} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (unif_absolutelyContinuous Real.volume_singleton)
    filter_upwards [ha, hb] with x hx hx1
    exact ⟨hx.1, hx.2.lt_of_ne fun h => hx1 h⟩
  set g : ℝ → ℝ := S.indicator 1 with hg
  have hgm : Measurable g := measurable_one.indicator hS
  have hgb : ∀ x, |g x| ≤ 1 := fun x => by
    by_cases h : x ∈ S <;> simp [hg, h]
  have e1 : ∫ t, g (sn ((1 + t) / 2) - (1 + t) / 2) ∂unif = ∫ t, g ((1 + t) / 2) ∂unif := by
    rw [← integral_neg_eq_self (fun t => g ((1 + t) / 2)) unif]
    refine integral_congr_ae (hae.mono fun t ht => ?_)
    simp only [ContinuousModel.sn_half (Or.inl rfl) ht.1 ht.2]
    congr 1
    ring
  have e2 : ∫ t, g (sn ((-1 + t) / 2) - (-1 + t) / 2) ∂unif = ∫ t, g ((-1 + t) / 2) ∂unif := by
    rw [← integral_neg_eq_self (fun t => g ((-1 + t) / 2)) unif]
    refine integral_congr_ae (hae.mono fun t ht => ?_)
    simp only [ContinuousModel.sn_half (Or.inr rfl) ht.1 ht.2]
    congr 1
    ring
  have h1 := ContinuousModel.unif_half g (ContinuousModel.integrable_of_bdd hgm hgb)
  have h2 := ContinuousModel.unif_half (fun t => g (sn t - t))
    (ContinuousModel.integrable_of_bdd (hgm.comp hm) fun x => hgb _)
  rw [e1, e2, h1] at h2
  have h3 : unif.real ((fun t => sn t - t) ⁻¹' S) = unif.real S := by
    rw [← integral_indicator_one hS, ← integral_indicator_one (hm hS)]
    exact h2.symm
  rw [Measure.map_apply hm hS]
  exact (measureReal_eq_measureReal_iff).1 h3

theorem measurePreserving_refl (N : ℕ) : MeasurePreserving (refl (N := N)) (cube N) (cube N) :=
  measurePreserving_pi (fun _ => unif) (fun _ => unif) (f := fun _ t => sn t - t) fun _ =>
    measurePreserving_refl_one

theorem abs_refl {w : Fin N → ℝ} (hw : ∀ j, |w j| ≤ 1) (j : Fin N) : |refl w j| = 1 - |w j| := by
  have h := hw j
  unfold refl
  rcases le_or_gt 0 (w j) with h0 | h0
  · rw [ContinuousModel.sn_of_nonneg h0]
    rw [abs_of_nonneg h0] at h ⊢
    exact abs_of_nonneg (by linarith)
  · rw [ContinuousModel.sn_of_neg h0]
    rw [abs_of_neg h0] at h ⊢
    rw [abs_of_nonpos (by linarith)]
    ring

theorem sn_refl {w : Fin N → ℝ} (hw : ∀ j, -1 < w j ∧ w j ≤ 1) (j : Fin N) :
    sn (refl w j) = sn (w j) := by
  obtain ⟨h1, h2⟩ := hw j
  unfold refl
  rcases le_or_gt 0 (w j) with h0 | h0
  · rw [ContinuousModel.sn_of_nonneg h0]
    exact ContinuousModel.sn_of_nonneg (by linarith)
  · rw [ContinuousModel.sn_of_neg h0]
    exact ContinuousModel.sn_of_neg (by linarith)

theorem expSum_refl (b : Fin N → ℝ) {w : Fin N → ℝ} (hw : ∀ j, -1 < w j ∧ w j ≤ 1) {x : ℝ}
    (hx : 0 < x) : expSum b (refl w) x⁻¹ = x⁻¹ * expSum b w x := by
  unfold expSum
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [abs_refl (fun j => abs_le.2 ⟨(hw j).1.le, (hw j).2⟩), sn_refl hw, sub_sub_cancel,
    Real.inv_rpow hx.le, Real.rpow_sub hx, Real.rpow_one]
  field_simp

theorem expSum_one (b w : Fin N → ℝ) : expSum b w 1 = sig b w := by
  simp only [expSum, Real.one_rpow, mul_one]
  rfl

/-- The number of positive zeros, for almost every point of the cube. -/
theorem roots_le_all (hN : 1 ≤ N) {b : Fin N → ℝ} (hb : ∀ j, 0 < b j) : ∀ᵐ w ∂cube N,
    {x ∈ Set.Ioi (0 : ℝ) | expSum b w x = 0}.encard
      ≤ ((crossings (path b w) (Set.Ioi 0) + crossings (path b (refl w)) (Set.Ioi 0)
        + if sig b w = 0 then 1 else 0 : ℕ) : ℕ∞) := by
  have hne : ∀ᵐ w ∂cube N, ∀ j, w j ≠ -1 := by
    refine ae_all_iff.2 fun j => ?_
    have h : ∀ᵐ x ∂unif, x ≠ -1 :=
      measure_eq_zero_iff_ae_notMem.1 (unif_absolutelyContinuous Real.volume_singleton)
    exact (measurePreserving_eval (fun _ : Fin N => unif) j).quasiMeasurePreserving.ae h
  filter_upwards [ae_distinct N, hne] with w ⟨h1, _, h3⟩ h4
  have hw : ∀ j, -1 < w j ∧ w j ≤ 1 := fun j =>
    ⟨(abs_le.1 (h1 j)).1.lt_of_ne (h4 j).symm, (abs_le.1 (h1 j)).2⟩
  have r1 := roots_le hN hb h1 h3
  have r2 := roots_le (w := refl w) hN hb
    (fun j => by rw [abs_refl h1]; linarith [abs_nonneg (w j)])
    fun i j hij => by
      rw [abs_refl h1, abs_refl h1]
      exact fun h => h3 i j hij (by linarith)
  have r3 : {x : ℝ | x = 1 ∧ sig b w = 0}.encard ≤ ((if sig b w = 0 then 1 else 0 : ℕ) : ℕ∞) := by
    split_ifs with h
    · exact Set.encard_le_one_iff.2 fun x y hx hy => hx.1.trans hy.1.symm
    · simp [h]
  have hsub : {x ∈ Set.Ioi (0 : ℝ) | expSum b w x = 0}
      ⊆ ({x ∈ Set.Ioo (0 : ℝ) 1 | expSum b w x = 0}
        ∪ (fun x => x⁻¹) '' {x ∈ Set.Ioo (0 : ℝ) 1 | expSum b (refl w) x = 0})
        ∪ {x : ℝ | x = 1 ∧ sig b w = 0} := by
    rintro x ⟨hx, hx0⟩
    have hx : 0 < x := hx
    rcases lt_trichotomy x 1 with h | h | h
    · exact Or.inl (Or.inl ⟨⟨hx, h⟩, hx0⟩)
    · refine Or.inr ⟨h, ?_⟩
      rw [← expSum_one, ← h]
      exact hx0
    · refine Or.inl (Or.inr ⟨x⁻¹, ⟨⟨inv_pos.2 hx, inv_lt_one_of_one_lt₀ h⟩, ?_⟩, inv_inv x⟩)
      rw [expSum_refl b hw hx, hx0, mul_zero]
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans ?_)
  push_cast
  refine add_le_add ((Set.encard_union_le _ _).trans (add_le_add r1 ?_)) (by exact_mod_cast r3)
  exact (Set.encard_image_le _ _).trans r2

/-- **The mean number of positive zeros** is at most every bound that `2 * meanCross` satisfies for
generic magnitudes. -/
theorem final_upper (hN : 1 ≤ N) {b : Fin N → ℝ} (hb : ∀ j, 0 < b j) {C : ℝ}
    (hC : ∀ b' : Fin N → ℝ, Generic b' → 2 * meanCross b' ≤ C) :
    ∫⁻ w, ({x ∈ Set.Ioi (0 : ℝ) | expSum b w x = 0}.encard : ENNReal) ∂cube N ≤ ENNReal.ofReal C := by
  have hZ : MeasurableSet {w | sig b w = 0} :=
    measurableSet_eq_fun (ContinuousModel.measurable_sig b) measurable_const
  set F : (Fin N → ℝ) → ℝ := fun w => (crossings (path b w) (Set.Ioi 0) : ℝ)
    + crossings (path b (refl w)) (Set.Ioi 0) + if sig b w = 0 then 1 else 0 with hF
  have i1 := integrable_crossings b
  have i2 : Integrable (fun w => (crossings (path b (refl w)) (Set.Ioi 0) : ℝ)) (cube N) :=
    (measurePreserving_refl N).integrable_comp_of_integrable i1
  have i3 : Integrable (fun w => if sig b w = 0 then (1 : ℝ) else 0) (cube N) :=
    ContinuousModel.integrable_of_bdd (Measurable.ite hZ measurable_const measurable_const) (C := 1)
      fun w => by split_ifs <;> simp
  have e2 : ∫ w, (crossings (path b (refl w)) (Set.Ioi 0) : ℝ) ∂cube N = meanCross b := by
    have h := integral_map (μ := cube N) (measurePreserving_refl N).measurable.aemeasurable
      (measurable_crossings b).aestronglyMeasurable
    rw [(measurePreserving_refl N).map_eq] at h
    exact h.symm
  have hle : ∫ w, F w ∂cube N ≤ C := by
    have h : ∫ w, F w ∂cube N = meanCross b + meanCross b + (cube N).real {w | sig b w = 0} := by
      rw [ContinuousModel.real_eq_integral _ hZ]
      nth_rewrite 2 [← e2]
      rw [meanCross, ← integral_add i1 i2]
      exact integral_add (i1.add i2) i3
    linarith [le_of_generic hN hb hC]
  have hF0 : ∀ w, 0 ≤ F w := fun w => by
    simp only [hF]
    split_ifs <;> positivity
  calc ∫⁻ w, ({x ∈ Set.Ioi (0 : ℝ) | expSum b w x = 0}.encard : ENNReal) ∂cube N
      ≤ ∫⁻ w, ENNReal.ofReal (F w) ∂cube N := by
        refine lintegral_mono_ae ((roots_le_all hN hb).mono fun w hw => ?_)
        refine (ENat.toENNReal_le.2 hw).trans_eq ?_
        rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
        congr 1
        simp only [hF]
        push_cast
        rfl
    _ = ENNReal.ofReal (∫ w, F w ∂cube N) :=
        (ofReal_integral_eq_lintegral_ofReal ((i1.add i2).add i3) (ae_of_all _ hF0)).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hle

end Shepp
