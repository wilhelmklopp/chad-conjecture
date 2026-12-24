import Shepp.Signs.Basic
import Shepp.Exponents.Roots

/-!
# From fair signs to generic magnitudes near one

All magnitudes `1` are not generic: positions of the particle, or its final velocity, can be `0`. We move
the magnitudes a little in a direction `g` and back. For each of the two moves the number of zeros in
`(0, 1)` is at most the number of passages, and if the final velocity is `0`, one of the two moves has an
additional passage. This pays for the zeros at `1` and `-1`.
-/

open MeasureTheory Finset Filter Topology

namespace Shepp.Signs

open Reduction Descartes

variable {n N : ℕ}

/-! ### Positions and their sign changes -/

/-- The position at time `k + 1`. -/
def X (a : Fin (n + 1) → ℝ) (k : ℕ) : ℝ := pos a (k + 1)

/-- The number of zeros in `(0, 1)`. -/
noncomputable def Z (a : Fin (n + 1) → ℝ) : ℕ := (realZeros a ∩ Set.Ioo 0 1).ncard

theorem X_zero (a : Fin (n + 1) → ℝ) : X a 0 = a 0 := by
  unfold X pos
  rw [Fin.sum_univ_succ]
  simp

theorem X_add (a d : Fin (n + 1) → ℝ) (δ : ℝ) (k : ℕ) :
    X (fun j => a j + δ * d j) k = X a k + δ * X d k := by
  unfold X pos
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem sum_move (a d : Fin (n + 1) → ℝ) (δ : ℝ) :
    ∑ j, (a j + δ * d j) = ∑ j, a j + δ * ∑ j, d j := by
  rw [sum_add_distrib, mul_sum]

theorem X_tail (a : Fin (n + 1) → ℝ) {K k : ℕ} (hK : n ≤ K) (hk : K ≤ k) :
    X a k = X a K + ((k : ℝ) - K) * ∑ j, a j := by
  have h1 : X a K = X a n + ((K : ℝ) - n) * ∑ j, a j := pos_tail a hK
  have h2 : X a k = X a n + ((k : ℝ) - n) * ∑ j, a j := pos_tail a (hK.trans hk)
  rw [h2, h1]
  ring

theorem X_succ (a : Fin (n + 1) → ℝ) {k : ℕ} (hk : n ≤ k) : X a (k + 1) = X a k + ∑ j, a j := by
  rw [X_tail a hk (Nat.le_succ k)]
  push_cast
  ring

/-- Sign changes up to a late time, and the one that is still to come, are passages. -/
theorem chg_add_le (a : Fin (n + 1) → ℝ) (k : ℕ) (hk : n ≤ k) :
    chg (X a) k + (if X a k * ∑ j, a j < 0 then 1 else 0) ≤ passages a := by
  induction k, hk using Nat.le_induction with
  | base =>
    unfold passages
    refine Nat.add_le_add ?_ le_rfl
    refine card_le_card_of_injOn (fun j => j + 1) (fun j hj => ?_)
      (fun i _ j _ hij => Nat.succ_injective hij)
    have hj' := mem_filter.1 hj
    exact mem_filter.2 ⟨mem_range.2 (Nat.succ_lt_succ (mem_range.1 hj'.1)), hj'.2⟩
  | succ k hk ih =>
    have h := X_succ a hk
    refine le_trans ?_ ih
    rw [chg_succ, add_assoc]
    refine Nat.add_le_add_left ?_ _
    generalize X a (k + 1) = w at *
    generalize X a k = u at *
    generalize ∑ j, a j = V at *
    subst h
    by_cases h1 : u * (u + V) < 0
    · have h2 : u * V < 0 := by nlinarith [sq_nonneg u]
      have h3 : ¬ (u + V) * V < 0 := by nlinarith [sq_nonneg (u + V)]
      simp [h1, h2, h3]
    · by_cases h2 : (u + V) * V < 0
      · have h3 : u * V < 0 := by nlinarith [sq_nonneg V]
        simp [h1, h2, h3]
      · simp [h1, h2]

theorem chg_le (a : Fin (n + 1) → ℝ) (k : ℕ) : chg (X a) k ≤ passages a := by
  rcases le_total n k with h | h
  · exact (Nat.le_add_right _ _).trans (chg_add_le a k h)
  · exact (chg_mono _ h).trans ((Nat.le_add_right _ _).trans (chg_add_le a n le_rfl))

/-- Descartes' rule with the signs taken from another sequence `c` without zeros. -/
theorem Z_le {a : Fin (n + 1) → ℝ} (h0 : a 0 ≠ 0) {c : ℕ → ℝ} (hc : ∀ k, c k ≠ 0) {φ : ℕ → ℕ}
    (hφ : Monotone φ) {s : ℕ} (hs : ∀ k, chg c (φ k) ≤ s) (hsg : ∀ k, 0 ≤ c (φ k) * X a k) :
    Z a ≤ s := by
  have hf : (realZeros a ∩ Set.Ioo 0 1).Finite :=
    (realZeros_finite a 0 h0).subset Set.inter_subset_left
  rw [Z, Set.ncard_eq_toFinset_card _ hf]
  refine card_zeros_le s (X a) (gr_pos a) ⟨0, by rwa [X_zero]⟩ (c 0) (hc 0) (fun k => chg c (φ k))
    ((chg_mono c).comp hφ) hs (fun k => ?_) _ fun x hx => ?_
  · exact sign_nonneg (chg_sign (n := φ k) (fun i _ => hc i) (φ k) le_rfl) (hsg k)
  · obtain ⟨h2, h1⟩ := (Set.Finite.mem_toFinset hf).1 hx
    have h3 : ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0 := h2
    exact ⟨h1, (hasSum_pos a h1).tsum_eq.trans (by rw [h3, zero_div])⟩

/-! ### Small moves -/

theorem ev_pos {u : ℝ} (hu : u ≠ 0) (x : ℝ) : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < (u + δ * x) * u := by
  have h : Tendsto (fun δ : ℝ => (u + δ * x) * u) (𝓝 0) (𝓝 (u * u)) :=
    Continuous.tendsto' (by fun_prop) 0 _ (by simp)
  exact h.eventually_const_lt (mul_self_pos.2 hu)

theorem ev_signs (a d : Fin (n + 1) → ℝ) (K : ℕ) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ k ∈ range (K + 1), 0 ≤ X (fun j => a j + δ * d j) k * X a k := by
  refine (eventually_all_finset _).2 fun k _ => ?_
  by_cases h : X a k = 0
  · exact Eventually.of_forall fun δ => by rw [h, mul_zero]
  · exact (ev_pos h (X d k)).mono fun δ hδ => by rw [X_add]; exact hδ.le

/-- Final velocity not `0`. -/
theorem ev_ne {a : Fin (n + 1) → ℝ} (h0 : a 0 ≠ 0) (hV : ∑ j, a j ≠ 0) (d : Fin (n + 1) → ℝ) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), NoRel (fun j => a j + δ * d j) → Z a ≤ passages fun j => a j + δ * d j := by
  have hVV := mul_self_pos.2 hV
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < X a (n + m) * ∑ j, a j := by
    obtain ⟨m, hm⟩ := exists_nat_gt (-(X a n * ∑ j, a j) / ((∑ j, a j) * ∑ j, a j))
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ hVV] at hm
    rw [X_tail a le_rfl (Nat.le_add_right n m)]
    push_cast
    linarith
  have hK : Tendsto (fun δ : ℝ => (X a (n + m) + δ * X d (n + m)) * ∑ j, a j) (𝓝 0)
      (𝓝 (X a (n + m) * ∑ j, a j)) := Continuous.tendsto' (by fun_prop) 0 _ (by simp)
  filter_upwards [ev_signs a d (n + m), hK.eventually_const_lt hm, ev_pos hV (∑ j, d j)]
    with δ h1 h2 h3 hN
  refine Z_le h0 (c := X fun j => a j + δ * d j) (fun k => hN.pos_ne_zero (k + 1) (by omega))
    (φ := id) monotone_id (fun k => chg_le _ k) fun k => ?_
  rcases le_total k (n + m) with hk | hk
  · exact h1 k (mem_range.2 (by omega))
  rw [← X_add] at h2
  rw [← sum_move] at h3
  have hk' : (0 : ℝ) ≤ (k : ℝ) - (n + m : ℕ) := sub_nonneg.2 (by exact_mod_cast hk)
  have p1 : 0 < X a k * ∑ j, a j := by
    rw [X_tail a (Nat.le_add_right n m) hk]
    linarith [mul_nonneg hk' hVV.le]
  have p2 : 0 < X (fun j => a j + δ * d j) k * ∑ j, a j := by
    rw [X_tail _ (Nat.le_add_right n m) hk]
    linarith [mul_nonneg hk' h3.le]
  by_contra! h
  have h : X (fun j => a j + δ * d j) k * X a k < 0 := h
  linarith [mul_pos p2 p1, mul_neg_of_neg_of_pos h hVV]

/-- Final velocity `0`: moves to one side give an additional passage. -/
theorem ev_zero {a : Fin (n + 1) → ℝ} (h0 : a 0 ≠ 0) (hV : ∑ j, a j = 0) {d : Fin (n + 1) → ℝ}
    (hd : NoRel d) : ∃ q : ℝ, q ≠ 0 ∧ ∀ᶠ δ in 𝓝 (0 : ℝ), NoRel (fun j => a j + δ * d j) →
      Z a + (if δ * q < 0 then 1 else 0) ≤ passages fun j => a j + δ * d j := by
  classical
  obtain ⟨l, hln, hl0, hl1⟩ : ∃ l ≤ n, X a l ≠ 0 ∧ ∀ k, l < k → k ≤ n → X a k = 0 :=
    ⟨Nat.findGreatest (fun k => X a k ≠ 0) n, Nat.findGreatest_le n,
      Nat.findGreatest_spec (P := fun k => X a k ≠ 0) (Nat.zero_le n) (by rwa [X_zero]),
      fun k h1 h2 => not_not.1 (Nat.findGreatest_is_greatest (P := fun k => X a k ≠ 0) h1 h2)⟩
  have htail : ∀ k, n ≤ k → X a k = X a n := fun k hk => by
    rw [X_tail a le_rfl hk, hV, mul_zero, add_zero]
  have key : ∀ᶠ δ in 𝓝 (0 : ℝ), NoRel (fun j => a j + δ * d j) →
      Z a ≤ chg (X fun j => a j + δ * d j) l := by
    filter_upwards [ev_signs a d l] with δ h1 hN
    refine Z_le h0 (c := X fun j => a j + δ * d j) (fun k => hN.pos_ne_zero (k + 1) (by omega))
      (φ := fun k => min k l) (fun i j h => min_le_min_right l h)
      (fun k => chg_mono _ (min_le_right k l)) fun k => ?_
    rcases le_or_gt k l with hk | hk
    · simp only [min_eq_left hk]
      exact h1 k (mem_range.2 (by omega))
    · simp only [min_eq_right hk.le]
      rcases hln.eq_or_lt with h | h
      · have e : X a k = X a l := by rw [htail k (by omega), h]
        rw [e]
        exact h1 l (mem_range.2 (by omega))
      · have e : X a k = 0 := by
          rcases le_total k n with h' | h'
          · exact hl1 k hk h'
          · rw [htail k h']
            exact hl1 n h le_rfl
        rw [e, mul_zero]
  rcases hln.eq_or_lt with h | h
  · have hn0 : X a n ≠ 0 := by rwa [h] at hl0
    refine ⟨X a n * ∑ j, d j, mul_ne_zero hn0 hd.sum_ne_zero, ?_⟩
    filter_upwards [key, ev_pos hn0 (X d n)] with δ h1 h2 hN
    have h3 := h1 hN
    rw [h] at h3
    refine (Nat.add_le_add h3 ?_).trans (chg_add_le _ n le_rfl)
    by_cases h4 : δ * (X a n * ∑ j, d j) < 0
    · have h5 : X (fun j => a j + δ * d j) n * ∑ j, (a j + δ * d j) < 0 := by
        rw [sum_move, hV, zero_add, X_add]
        exact sign_neg h2 (by linarith)
      rw [ite_eq_left h4, ite_eq_left h5]
    · rw [ite_eq_right h4]
      exact Nat.zero_le _
  · have e0 := hl1 (l + 1) (by omega) h
    refine ⟨X a l * X d (l + 1), mul_ne_zero hl0 (hd.pos_ne_zero _ (by omega)), ?_⟩
    filter_upwards [key, ev_pos hl0 (X d l)] with δ h1 h2 hN
    refine le_trans ?_ (chg_le _ (l + 1))
    rw [chg_succ]
    refine Nat.add_le_add (h1 hN) ?_
    by_cases h4 : δ * (X a l * X d (l + 1)) < 0
    · have h5 : X (fun j => a j + δ * d j) l * X (fun j => a j + δ * d j) (l + 1) < 0 := by
        rw [X_add, X_add, e0, zero_add]
        exact sign_neg h2 (by linarith)
      rw [ite_eq_left h4, ite_eq_left h5]
    · rw [ite_eq_right h4]
      exact Nat.zero_le _

/-- A small move and its opposite. -/
theorem ev_two {a : Fin (n + 1) → ℝ} (h0 : a 0 ≠ 0) {d : Fin (n + 1) → ℝ} (hd : NoRel d) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), NoRel (fun j => a j + δ * d j) → NoRel (fun j => a j + -δ * d j) →
      2 * Z a + (if ∑ j, a j = 0 then 1 else 0)
        ≤ passages (fun j => a j + δ * d j) + passages fun j => a j + -δ * d j := by
  have hn : Tendsto (fun δ : ℝ => -δ) (𝓝 0) (𝓝 0) := continuous_neg.tendsto' 0 0 neg_zero
  by_cases hV : ∑ j, a j = 0
  · obtain ⟨q, hq, hE⟩ := ev_zero h0 hV hd
    have a1 := hE.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have a2 := (hn.eventually hE).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [a1, a2, self_mem_nhdsWithin] with δ c1 c2 hδ n1 n2
    have hδ : 0 < δ := hδ
    have c1 := c1 n1
    have c2 := c2 n2
    rw [ite_eq_left hV]
    rcases lt_or_gt_of_ne hq with h | h
    · rw [ite_eq_left (mul_neg_of_pos_of_neg hδ h)] at c1
      have := (Nat.le_add_right _ _).trans c2
      omega
    · rw [ite_eq_left (mul_neg_of_neg_of_pos (neg_lt_zero.2 hδ) h)] at c2
      have := (Nat.le_add_right _ _).trans c1
      omega
  · have hE := ev_ne h0 hV d
    have a1 := hE.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have a2 := (hn.eventually hE).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [a1, a2] with δ c1 c2 n1 n2
    have c1 := c1 n1
    have c2 := c2 n2
    rw [ite_eq_right hV]
    omega

/-! ### All real zeros -/

theorem ncard_Ioi_le_Z {a : Fin (n + 1) → ℝ} (h1 : a (Fin.last n) ≠ 0) :
    (realZeros a ∩ Set.Ioi 1).ncard ≤ Z fun l => a (Fin.rev l) := by
  refine Set.ncard_le_ncard_of_injOn (fun x => x⁻¹) ?_ (fun x _ y _ h => inv_injective h)
    ((realZeros_finite (fun l => a (Fin.rev l)) 0 (by simpa using h1)).subset Set.inter_subset_left)
  intro x hx
  have hx1 : (1 : ℝ) < x := hx.2
  have hx0 : 0 < x := one_pos.trans hx1
  exact ⟨inv_mem_realZeros_rev a x hx0.ne' hx.1, inv_pos.mpr hx0, inv_lt_one_of_one_lt₀ hx1⟩

theorem ncard_one_le (a : Fin (n + 1) → ℝ) :
    (realZeros a ∩ {1}).ncard ≤ if ∑ j, a j = 0 then 1 else 0 := by
  by_cases h : ∑ j, a j = 0
  · rw [ite_eq_left h]
    exact (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_singleton _)).trans
      (Set.ncard_singleton _).le
  · have e : realZeros a ∩ {1} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨h1, h2⟩
      have h2 : x = 1 := h2
      have h3 : ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0 := h1
      rw [h2] at h3
      exact h (by simpa using h3)
    rw [e, Set.ncard_empty]
    exact Nat.zero_le _

/-- All real zeros, by the four intervals `(0, 1)`, `(1, ∞)`, `(-1, 0)`, `(-∞, -1)` and the points `1`
and `-1`. -/
theorem ncard_le_Z {a : Fin (n + 1) → ℝ} (h0 : a 0 ≠ 0) (hl : a (Fin.last n) ≠ 0) :
    (realZeros a).ncard ≤ Z a + Z (fun l => a (Fin.rev l)) + Z (alt a) + Z (fun l => alt a (Fin.rev l))
      + (if ∑ j, a j = 0 then 1 else 0) + if ∑ j, alt a j = 0 then 1 else 0 := by
  have hfin := realZeros_finite a 0 h0
  have h1 : (realZeros a ∩ Set.Ioo 0 1).ncard ≤ Z a := le_rfl
  have h2 := ncard_Ioi_le_Z hl
  have h3 : (realZeros (alt a) ∩ Set.Ioo 0 1).ncard ≤ Z (alt a) := le_rfl
  have h4 := ncard_Ioi_le_Z (a := alt a) (mul_ne_zero (pow_ne_zero _ (by norm_num)) hl)
  have h5 := ncard_one_le a
  have h6 := ncard_one_le (alt a)
  rw [ncard_realZeros_alt] at h3 h4 h6
  have hcover : realZeros a ⊆ (realZeros a ∩ Set.Ioo 0 1) ∪ (realZeros a ∩ Set.Ioi 1)
      ∪ (realZeros a ∩ {x | -x ∈ Set.Ioo (0 : ℝ) 1}) ∪ (realZeros a ∩ {x | -x ∈ Set.Ioi (1 : ℝ)})
      ∪ (realZeros a ∩ {1}) ∪ (realZeros a ∩ {x | -x ∈ ({1} : Set ℝ)}) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply h0
      have h : ∑ l : Fin (n + 1), a l * (0 : ℝ) ^ (l : ℕ) = 0 := hx
      rw [Fin.sum_univ_succ] at h
      simpa using h
    rcases lt_or_gt_of_ne hx0 with h | h
    · rcases lt_trichotomy (-x) 1 with h' | h' | h'
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, neg_pos.2 h, h'⟩)))
      · exact Or.inr ⟨hx, h'⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hx, h'⟩))
    · rcases lt_trichotomy x 1 with h' | h' | h'
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hx, h, h'⟩))))
      · exact Or.inl (Or.inr ⟨hx, h'⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, h'⟩))))
  have h7 := Set.ncard_le_ncard hcover (hfin.subset (by
    intro x hx
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx <;> exact hx.1))
  refine h7.trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ h6))
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ h5)
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ h4)
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ h3)
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add h1 h2)

/-! ### Averaging -/

theorem sg_ne (e : Bool) : sg e ≠ 0 := by cases e <;> simp [sg]

theorem sum_rev (F : (Fin (n + 1) → ℝ) → ℕ) :
    ∑ e : Fin (n + 1) → Bool, F (fun l => sg (e (Fin.rev l)))
      = ∑ e : Fin (n + 1) → Bool, F fun j => sg (e j) :=
  Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)) _ _ fun _ => rfl

theorem sum_alt (F : (Fin (n + 1) → ℝ) → ℕ) :
    ∑ e : Fin (n + 1) → Bool, F (alt fun j => sg (e j))
      = ∑ e : Fin (n + 1) → Bool, F fun j => sg (e j) := by
  refine Fintype.sum_equiv (flipE fun j => decide (Odd (j : ℕ))) _ _ fun e =>
    congrArg F (funext fun j => ?_)
  show (-1) ^ (j : ℕ) * sg (e j) = sg (xor (e j) (decide (Odd (j : ℕ))))
  rcases Nat.even_or_odd (j : ℕ) with h | h
  · rw [h.neg_one_pow, decide_eq_false (Nat.not_odd_iff_even.2 h)]
    cases e j <;> simp [sg]
  · rw [h.neg_one_pow, decide_eq_true h]
    cases e j <;> simp [sg]

theorem zeros_sum_le (n : ℕ) :
    ∑ e : Fin (n + 1) → Bool, (realZeros fun j => sg (e j)).ncard
      ≤ 2 * ∑ e : Fin (n + 1) → Bool,
          (2 * Z (fun j => sg (e j)) + if ∑ j, sg (e j) = 0 then 1 else 0) := by
  have h := sum_le_sum fun (e : Fin (n + 1) → Bool) (_ : e ∈ univ) =>
    ncard_le_Z (a := fun j => sg (e j)) (sg_ne _) (sg_ne _)
  have r1 := sum_rev (n := n) Z
  have r2 := sum_alt (n := n) Z
  have r3 : ∑ e : Fin (n + 1) → Bool, Z (fun l => alt (fun j => sg (e j)) (Fin.rev l))
      = ∑ e : Fin (n + 1) → Bool, Z (fun l => sg (e (Fin.rev l))) :=
    sum_alt (fun a => Z fun l => a (Fin.rev l))
  have r4 : ∑ e : Fin (n + 1) → Bool, (if ∑ j, alt (fun j => sg (e j)) j = 0 then 1 else 0)
      = ∑ e : Fin (n + 1) → Bool, (if ∑ j, sg (e j) = 0 then 1 else 0) :=
    sum_alt (fun a => if ∑ j, a j = 0 then 1 else 0)
  simp only [sum_add_distrib] at h
  rw [r4, r3, r2, r1] at h
  simp only [sum_add_distrib, ← mul_sum]
  omega

theorem noRel_sg {b : Fin N → ℝ} (hb : NoRel b) (e : Fin N → Bool) (π : Equiv.Perm (Fin N)) :
    NoRel fun j => sg (e j) * b (π j) := by
  have h := hb.comp (fun j => Increment.sgZ (e j)) (fun j => Increment.sgZ_ne _) π
  simpa only [Increment.sgZ_cast] using h

/-- A bound for the mean number of passages for generic magnitudes near `1` bounds the mean number of
real zeros of a polynomial with fair signs as coefficients. -/
theorem signs_le {n : ℕ} (hn : 1 ≤ n) {C η : ℝ} (hη : 0 < η)
    (h : ∀ b : Fin (n + 1) → ℝ, Generic b → (∀ j, |b j - 1| < η) → meanPass b ≤ C) :
    (∑ e : Fin (n + 1) → Bool, ((realZeros fun j => sg (e j)).ncard : ℝ)) / 2 ^ (n + 1) ≤ 4 * C := by
  have _ := hn
  obtain ⟨g, hg⟩ := exists_direction (n + 1)
  have hg' : NoRel g := hg
  obtain ⟨δ, hδ, hgen⟩ := exists_moves (b := fun _ => (1 : ℝ)) (fun _ => one_pos) hg
  have hev := eventually_all.2 fun π : Equiv.Perm (Fin (n + 1)) =>
    eventually_all.2 fun e : Fin (n + 1) → Bool =>
      ev_two (a := fun j => sg (e j)) (sg_ne _) (noRel_sg hg' e π)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, |t * g j| < η := by
    refine Eventually.filter_mono nhdsWithin_le_nhds (eventually_all.2 fun j => ?_)
    have ht : Tendsto (fun t : ℝ => |t * g j|) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 _ (by simp)
    exact ht.eventually_lt_const hη
  obtain ⟨m, h1, h2⟩ := (hδ.eventually (hev.and hnear)).exists
  obtain ⟨g1, g2⟩ := hgen m
  generalize δ m = t at *
  have c1 := h _ g1 fun j => by rw [add_sub_cancel_left]; exact h2 j
  have c2 := h _ g2 fun j => by rw [add_sub_cancel_left, neg_mul, abs_neg]; exact h2 j
  have key : ∀ (π : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1) → Bool),
      2 * Z (fun j => sg (e j)) + (if ∑ j, sg (e j) = 0 then 1 else 0)
        ≤ passages (fun j => sg (e j) * (1 + t * g (π j)))
          + passages (fun j => sg (e j) * (1 + -t * g (π j))) := by
    intro π e
    have e1 : ∀ s : ℝ, (fun j => sg (e j) * (1 + s * g (π j)))
        = fun j => sg (e j) + s * (sg (e j) * g (π j)) := fun s => funext fun j => by ring
    have n1 := noRel_sg (b := fun j => 1 + t * g j) g1.2 e π
    have n2 := noRel_sg (b := fun j => 1 + -t * g j) g2.2 e π
    simp only [e1] at n1 n2 ⊢
    exact h1 π e n1 n2
  have h5 := zeros_sum_le n
  set S : ℕ := ∑ e : Fin (n + 1) → Bool,
    (2 * Z (fun j => sg (e j)) + if ∑ j, sg (e j) = 0 then 1 else 0) with hS
  have h5' : (∑ e : Fin (n + 1) → Bool, ((realZeros fun j => sg (e j)).ncard : ℝ)) ≤ 2 * (S : ℝ) := by
    exact_mod_cast h5
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
  have h6 : ((n + 1).factorial : ℝ) * S ≤ (n + 1).factorial * (2 ^ (n + 1) *
      (meanPass (fun j => 1 + t * g j) + meanPass fun j => 1 + -t * g j)) := by
    rw [← mul_assoc, mul_add, Increment.meanPass_eq, Increment.meanPass_eq, ← sum_add_distrib]
    calc ((n + 1).factorial : ℝ) * S = ∑ _π : Equiv.Perm (Fin (n + 1)), (S : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun π _ => by
          rw [← sum_add_distrib]
          exact_mod_cast sum_le_sum fun e _ => key π e
  have h7 := le_of_mul_le_mul_left h6 hf
  have h8 : (2 : ℝ) ^ (n + 1) * (meanPass (fun j => 1 + t * g j) + meanPass fun j => 1 + -t * g j)
      ≤ 2 ^ (n + 1) * (2 * C) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### The law of the coefficients -/

/-- The law of a fair sign. -/
noncomputable def signLaw : Measure ℝ := (2 : ENNReal)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

instance : IsProbabilityMeasure signLaw := ⟨by
  simp only [signLaw, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

theorem signLaw_apply (s : Set ℝ) : signLaw s = ∑ b : Bool, (2 : ENNReal)⁻¹ * s.indicator 1 (sg b) := by
  simp only [signLaw, smul_apply, add_apply, Measure.dirac_apply, smul_eq_mul, mul_add,
    Fintype.sum_bool, sg, ite_true, Bool.false_eq_true, ite_false]

/-- Independent fair signs are a uniformly random sign vector. -/
theorem pi_signLaw (N : ℕ) : Measure.pi (fun _ : Fin N => signLaw)
    = ∑ e : Fin N → Bool, ((2 : ENNReal)⁻¹ ^ N) • Measure.dirac fun j => sg (e j) := by
  refine Measure.pi_eq fun s _ => ?_
  simp only [signLaw_apply]
  rw [Fintype.prod_sum, _root_.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, ← Set.indicator_pi_one_apply, coe_univ]

theorem expectedZeros_signLaw (n : ℕ) :
    expectedZeros signLaw n
      = (∑ e : Fin (n + 1) → Bool, ((realZeros fun j => sg (e j)).ncard : ℝ)) / 2 ^ (n + 1) := by
  unfold expectedZeros
  rw [pi_signLaw, integral_finsetSum_measure fun e _ =>
    (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.pow_ne_top (by simp)), sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [integral_smul_measure, integral_dirac]
  simp [div_eq_inv_mul]

end Shepp.Signs
