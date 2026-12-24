import Shepp.Exponents.Basic

/-!
# One kick against all the others

`M = m + 1` kicks of sizes `a j > 0` come in uniformly random order at the times `0, 1, …, m`; exactly one of
them, the `i`-th, points in the negative direction. Summed over `i`, the mean number of changes of side of the
particle is at most `2 (1/2 + … + 1/M)` (`graded_one`), for all magnitudes.

After the negative kick the path is convex, so it is negative on one interval at most. This gives
`N ≤ [negative somewhere] * ([kick i is not the first] + [final velocity > 0])`. If the path is negative
somewhere, every kick that is at least as large comes after the kick `i`; and if the final velocity is not
negative, the path can't be negative somewhere both for an order and for the reversed order.
-/

open Finset

namespace Shepp

namespace Graded

variable {m : ℕ}

/-- Position at time `t` if the kick `v j` comes at time `σ j`. -/
noncomputable def posAt (v : Fin (m + 1) → ℝ) (σ : Equiv.Perm (Fin (m + 1))) (t : ℝ) : ℝ :=
  ∑ j, v j * max (t - ((σ j : ℕ) : ℝ)) 0

/-- The kicks `a`, the `i`-th one with a minus sign. -/
def oneNeg (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : Fin (m + 1) → ℝ := Function.update a i (-a i)

/-- The contribution of the positive kicks. -/
noncomputable def rest (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) (t : ℝ) : ℝ :=
  ∑ j ∈ univ.erase i, a j * max (t - ((σ j : ℕ) : ℝ)) 0

theorem posAt_oneNeg (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) (t : ℝ) :
    posAt (oneNeg a i) σ t = rest a i σ t - a i * max (t - ((σ i : ℕ) : ℝ)) 0 := by
  unfold posAt rest oneNeg
  rw [← Finset.add_sum_erase _ _ (mem_univ i), Function.update_self]
  have : ∑ j ∈ univ.erase i, Function.update a i (-a i) j * max (t - ((σ j : ℕ) : ℝ)) 0
      = ∑ j ∈ univ.erase i, a j * max (t - ((σ j : ℕ) : ℝ)) 0 :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]; ring

section Path

variable {a : Fin (m + 1) → ℝ} (ha : ∀ j, 0 < a j) {i : Fin (m + 1)} {σ : Equiv.Perm (Fin (m + 1))}

include ha

theorem rest_nonneg (t : ℝ) : 0 ≤ rest a i σ t :=
  sum_nonneg fun j _ => mul_nonneg (ha j).le (le_max_right _ _)

/-- A negative position comes after the negative kick, and there the path is `rest - a i * (t - σ i)`. -/
theorem neg_after {t : ℝ} (h : posAt (oneNeg a i) σ t < 0) :
    ((σ i : ℕ) : ℝ) < t ∧ rest a i σ t < a i * (t - ((σ i : ℕ) : ℝ)) := by
  rw [posAt_oneNeg] at h
  have h0 := rest_nonneg ha (i := i) (σ := σ) t
  have h1 : ((σ i : ℕ) : ℝ) < t := by
    by_contra h'
    rw [max_eq_right (by linarith)] at h
    linarith
  rw [max_eq_left (by linarith)] at h
  exact ⟨h1, by linarith⟩

omit ha in
theorem pos_le {t : ℝ} (h : 0 < posAt (oneNeg a i) σ t) (h' : ((σ i : ℕ) : ℝ) ≤ t) :
    a i * (t - ((σ i : ℕ) : ℝ)) < rest a i σ t := by
  rw [posAt_oneNeg, max_eq_left (by linarith)] at h
  linarith

/-- `rest` is convex. -/
theorem rest_convex {r s t : ℝ} (hrs : r < s) (hst : s < t) :
    (t - r) * rest a i σ s ≤ (t - s) * rest a i σ r + (s - r) * rest a i σ t := by
  unfold rest
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have key : (t - r) * max (s - ((σ j : ℕ) : ℝ)) 0
      ≤ (t - s) * max (r - ((σ j : ℕ) : ℝ)) 0 + (s - r) * max (t - ((σ j : ℕ) : ℝ)) 0 := by
    generalize ((σ j : ℕ) : ℝ) = p
    rcases le_total (s - p) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      exact add_nonneg (mul_nonneg (by linarith) (le_max_right _ _)) (mul_nonneg (by linarith) (le_max_right _ _))
    · rw [max_eq_left h]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (r - p) 0) (by linarith : 0 ≤ t - s)
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (t - p) 0) (by linarith : 0 ≤ s - r)
      nlinarith
  have := mul_le_mul_of_nonneg_left key (ha j).le
  linarith

/-- Not negative, positive, negative. -/
theorem no_neg_pos_neg {r s t : ℝ} (hrs : r < s) (hst : s < t) (h1 : posAt (oneNeg a i) σ r < 0)
    (h2 : 0 < posAt (oneNeg a i) σ s) (h3 : posAt (oneNeg a i) σ t < 0) : False := by
  obtain ⟨g1, k1⟩ := neg_after ha h1
  obtain ⟨g3, k3⟩ := neg_after ha h3
  have k2 := pos_le h2 (by linarith)
  have k := rest_convex ha (i := i) (σ := σ) hrs hst
  have e1 := mul_lt_mul_of_pos_left k1 (by linarith : 0 < t - s)
  have e2 := mul_lt_mul_of_pos_left k2 (by linarith : 0 < t - r)
  have e3 := mul_lt_mul_of_pos_left k3 (by linarith : 0 < s - r)
  nlinarith

/-- If the negative kick comes first, there is no negative position after a positive one. -/
theorem no_pos_neg (h0 : (σ i : ℕ) = 0) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (h1 : 0 < posAt (oneNeg a i) σ r) (h2 : posAt (oneNeg a i) σ s < 0) : False := by
  obtain ⟨-, k2⟩ := neg_after ha h2
  have k1 := pos_le h1 (by rw [h0]; push_cast; exact hr.le)
  have k := rest_convex ha (i := i) (σ := σ) hr hrs
  have hz : rest a i σ 0 = 0 := sum_eq_zero fun j _ => by
    rw [max_eq_right (by simp), mul_zero]
  rw [h0] at k1 k2
  push_cast at k1 k2
  rw [hz] at k
  have e1 := mul_lt_mul_of_pos_left k1 (by linarith : 0 < s)
  have e2 := mul_lt_mul_of_pos_left k2 hr
  nlinarith

/-- From negative to positive only if the final velocity is positive. -/
theorem velocity_pos {r s : ℝ} (hrs : r < s) (h1 : posAt (oneNeg a i) σ r < 0)
    (h2 : 0 < posAt (oneNeg a i) σ s) : a i < ∑ j ∈ univ.erase i, a j := by
  obtain ⟨g1, k1⟩ := neg_after ha h1
  have k2 := pos_le h2 (by linarith)
  have h3 : rest a i σ s - rest a i σ r ≤ (∑ j ∈ univ.erase i, a j) * (s - r) := by
    unfold rest
    rw [← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (ha j).le
    rw [sub_le_iff_le_add]
    refine max_le ?_ (add_nonneg (by linarith) (le_max_right _ _))
    have := le_max_left (r - ((σ j : ℕ) : ℝ)) 0
    linarith
  by_contra h
  have h4 := mul_le_mul_of_nonneg_right (not_lt.1 h) (by linarith : 0 ≤ s - r)
  nlinarith

/-- The path is negative somewhere. -/
def Neg (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) : Prop :=
  ∃ t, posAt (oneNeg a i) σ t < 0

open Classical in
/-- **The number of changes of side.** -/
theorem crossings_le : (crossings (posAt (oneNeg a i) σ) (Set.Ioi 0) : ℝ)
    ≤ (if Neg a i σ ∧ (σ i : ℕ) ≠ 0 then 1 else 0)
      + if Neg a i σ ∧ a i < ∑ j ∈ univ.erase i, a j then 1 else 0 := by
  set X := posAt (oneNeg a i) σ with hX
  set B : ℕ := (if Neg a i σ ∧ (σ i : ℕ) ≠ 0 then 1 else 0)
      + if Neg a i σ ∧ a i < ∑ j ∈ univ.erase i, a j then 1 else 0 with hB
  have key : crossings X (Set.Ioi 0) ≤ B := by
    refine csSup_le ⟨0, fun _ => 1, fun i j h => absurd h (by omega), fun _ => by simp, fun i => i.elim0⟩ ?_
    rintro s ⟨r, hr, hr0, hs⟩
    -- the signs of neighbours
    have step : ∀ k (hk : k + 1 < s + 1), X (r ⟨k, by omega⟩) * X (r ⟨k + 1, hk⟩) < 0 := fun k hk =>
      hs ⟨k, by omega⟩
    have lt : ∀ k l (hk : k < s + 1) (hl : l < s + 1), k < l → r ⟨k, hk⟩ < r ⟨l, hl⟩ := fun k l hk hl h =>
      hr (by simpa using h)
    have pn : ∀ k (hk : k + 1 < s + 1), 0 < X (r ⟨k, by omega⟩) → X (r ⟨k + 1, hk⟩) < 0 := fun k hk h =>
      neg_of_mul_neg_right (step k hk) h.le
    have np : ∀ k (hk : k + 1 < s + 1), X (r ⟨k, by omega⟩) < 0 → 0 < X (r ⟨k + 1, hk⟩) := fun k hk h =>
      pos_of_mul_neg_right (step k hk) h.le
    have down : ∀ {u v : ℝ}, u ∈ Set.Ioi (0 : ℝ) → u < v → 0 < X u → X v < 0 → (σ i : ℕ) ≠ 0 :=
      fun hu huv h1 h2 h0 => no_pos_neg ha h0 hu huv h1 h2
    rcases Nat.lt_or_ge s 1 with h | h1
    · omega
    have h01 : X (r ⟨0, by omega⟩) ≠ 0 := fun h => by
      have := step 0 (by omega); rw [h, zero_mul] at this; exact lt_irrefl _ this
    rcases Nat.lt_or_ge s 2 with h | h2
    · -- one change
      obtain rfl : s = 1 := by omega
      rcases lt_or_gt_of_ne h01 with g | g
      · have g1 := np 0 (by omega) g
        have hv := velocity_pos ha (lt 0 1 (by omega) (by omega) one_pos) g g1
        have : Neg a i σ ∧ a i < ∑ j ∈ univ.erase i, a j := ⟨⟨_, g⟩, hv⟩
        rw [hB, ite_eq_left this]; omega
      · have g1 := pn 0 (by omega) g
        have hv := down (hr0 _) (lt 0 1 (by omega) (by omega) one_pos) g g1
        have : Neg a i σ ∧ (σ i : ℕ) ≠ 0 := ⟨⟨_, g1⟩, hv⟩
        rw [hB, ite_eq_left this]; omega
    · -- two changes: positive, negative, positive
      have g0 : 0 < X (r ⟨0, by omega⟩) := by
        by_contra g
        have g := lt_of_le_of_ne (not_lt.1 g) h01
        have g1 := np 0 (by omega) g
        exact no_neg_pos_neg ha (lt 0 1 (by omega) (by omega) (by omega)) (lt 1 2 (by omega) (by omega) (by omega))
          g g1 (pn 1 (by omega) g1)
      have g1 := pn 0 (by omega) g0
      have g2 := np 1 (by omega) g1
      have h3 : s < 3 := by
        by_contra h3
        exact no_neg_pos_neg ha (lt 1 2 (by omega) (by omega) (by omega)) (lt 2 3 (by omega) (by omega) (by omega))
          g1 g2 (pn 2 (by omega) g2)
      have c1 : Neg a i σ ∧ (σ i : ℕ) ≠ 0 :=
        ⟨⟨_, g1⟩, down (hr0 _) (lt 0 1 (by omega) (by omega) (by omega)) g0 g1⟩
      have c2 : Neg a i σ ∧ a i < ∑ j ∈ univ.erase i, a j :=
        ⟨⟨_, g1⟩, velocity_pos ha (lt 1 2 (by omega) (by omega) (by omega)) g1 g2⟩
      rw [hB, ite_eq_left c1, ite_eq_left c2]; omega
  have := (Nat.cast_le (α := ℝ)).2 key
  refine this.trans (le_of_eq ?_)
  rw [hB]; push_cast; rfl

/-- If the path is negative somewhere, all kicks that are at least as large come later. -/
theorem later_of_neg (h : Neg a i σ) {j : Fin (m + 1)} (hj : j ≠ i) (hle : a i ≤ a j) : σ i < σ j := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨g, k⟩ := neg_after ha ht
  by_contra hlt
  have h1 : ((σ j : ℕ) : ℝ) ≤ ((σ i : ℕ) : ℝ) := by exact_mod_cast not_lt.1 hlt
  have h2 : a j * max (t - ((σ j : ℕ) : ℝ)) 0 ≤ rest a i σ t :=
    single_le_sum (f := fun j => a j * max (t - ((σ j : ℕ) : ℝ)) 0)
      (fun j _ => mul_nonneg (ha j).le (le_max_right _ _)) (mem_erase.2 ⟨hj, mem_univ _⟩)
  have h3 : t - ((σ i : ℕ) : ℝ) ≤ max (t - ((σ j : ℕ) : ℝ)) 0 := le_trans (by linarith) (le_max_left _ _)
  have h4 := mul_le_mul hle h3 (by linarith) (ha j).le
  linarith

/-- If the final velocity is not negative and the path is negative somewhere, the moment of the other kicks
about the negative one is positive. -/
theorem moment_pos (h : Neg a i σ) (hv : a i ≤ ∑ j ∈ univ.erase i, a j) :
    0 < ∑ j ∈ univ.erase i, a j * (((σ j : ℕ) : ℝ) - ((σ i : ℕ) : ℝ)) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨g, k⟩ := neg_after ha ht
  have h1 : (∑ j ∈ univ.erase i, a j) * (t - ((σ i : ℕ) : ℝ)) - rest a i σ t
      ≤ ∑ j ∈ univ.erase i, a j * (((σ j : ℕ) : ℝ) - ((σ i : ℕ) : ℝ)) := by
    unfold rest
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (ha j).le
    have := le_max_left (t - ((σ j : ℕ) : ℝ)) 0
    linarith
  have h2 := mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ t - ((σ i : ℕ) : ℝ))
  linarith

/-- An order and its reverse are not both negative somewhere. -/
theorem not_both (hv : a i ≤ ∑ j ∈ univ.erase i, a j) (h : Neg a i σ) : ¬ Neg a i (σ.trans Fin.revPerm) := by
  intro h'
  have h1 := moment_pos ha h hv
  have h2 := moment_pos ha h' hv
  have h3 : ∑ j ∈ univ.erase i, a j * ((((σ.trans Fin.revPerm) j : ℕ) : ℝ) - (((σ.trans Fin.revPerm) i : ℕ) : ℝ))
      = -∑ j ∈ univ.erase i, a j * (((σ j : ℕ) : ℝ) - ((σ i : ℕ) : ℝ)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have e : ∀ l, (((σ.trans Fin.revPerm) l : ℕ) : ℝ) = m - ((σ l : ℕ) : ℝ) := fun l => by
      have h4 : (((σ.trans Fin.revPerm) l : ℕ)) + (σ l : ℕ) = m := by
        simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
        have := (σ l).isLt
        omega
      rw [eq_sub_iff_add_eq]
      exact_mod_cast h4
    rw [e, e]; ring
  rw [h3] at h2
  linarith

end Path

/-! ### Counting orders -/

open Classical in
/-- The probability of an event for the order. -/
noncomputable def pr (E : Equiv.Perm (Fin (m + 1)) → Prop) : ℝ := avgPerm fun σ => if E σ then 1 else 0

theorem fact_pos : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _

theorem avgPerm_mono {F G : Equiv.Perm (Fin (m + 1)) → ℝ} (h : ∀ σ, F σ ≤ G σ) : avgPerm F ≤ avgPerm G := by
  unfold avgPerm
  exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) fact_pos.le

theorem avgPerm_add (F G : Equiv.Perm (Fin (m + 1)) → ℝ) :
    avgPerm (fun σ => F σ + G σ) = avgPerm F + avgPerm G := by
  unfold avgPerm
  rw [sum_add_distrib, add_div]

theorem avgPerm_one : avgPerm (fun _ : Equiv.Perm (Fin (m + 1)) => (1 : ℝ)) = 1 := by
  unfold avgPerm
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self fact_pos.ne'

theorem avgPerm_comp (F : Equiv.Perm (Fin (m + 1)) → ℝ) (e : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 1))) :
    avgPerm (fun σ => F (e σ)) = avgPerm F := by
  unfold avgPerm
  rw [Equiv.sum_comp e F]

open Classical in
theorem pr_comp (E : Equiv.Perm (Fin (m + 1)) → Prop) (e : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 1))) :
    pr (fun σ => E (e σ)) = pr E :=
  avgPerm_comp (fun σ => if E σ then (1 : ℝ) else 0) e

theorem pr_mono {E E' : Equiv.Perm (Fin (m + 1)) → Prop} (h : ∀ σ, E σ → E' σ) : pr E ≤ pr E' :=
  avgPerm_mono fun σ => by
    by_cases h1 : E σ
    · rw [ite_eq_left h1, ite_eq_left (h σ h1)]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num

theorem pr_le_one (E : Equiv.Perm (Fin (m + 1)) → Prop) : pr E ≤ 1 := by
  rw [← avgPerm_one (m := m)]
  exact avgPerm_mono fun σ => by split_ifs <;> norm_num

theorem avgPerm_sum {ι : Type*} (S : Finset ι) (F : ι → Equiv.Perm (Fin (m + 1)) → ℝ) :
    avgPerm (fun σ => ∑ k ∈ S, F k σ) = ∑ k ∈ S, avgPerm (F k) := by
  unfold avgPerm
  rw [sum_comm, sum_div]

/-- The kick `i` is the first of the kicks in `S` with probability at most `1 / #S`. -/
theorem pr_first {S : Finset (Fin (m + 1))} {i : Fin (m + 1)} (hi : i ∈ S) :
    pr (fun σ => ∀ j ∈ S, j ≠ i → σ i < σ j) ≤ 1 / #S := by
  classical
  set E : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) → Prop := fun k σ => ∀ j ∈ S, j ≠ k → σ k < σ j with hE
  have h1 : ∀ k ∈ S, pr (E k) = pr (E i) := by
    intro k hk
    refine Eq.trans (congrArg pr (funext fun σ => propext ?_)) (pr_comp (E i) (Equiv.mulRight (Equiv.swap i k)))
    have hsw : ∀ j, (Equiv.mulRight (Equiv.swap i k)) σ j = σ (Equiv.swap i k j) := fun j => rfl
    simp only [hE, hsw, Equiv.swap_apply_left]
    have hS : ∀ j ∈ S, Equiv.swap i k j ∈ S := fun j hj => by
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    constructor
    · intro h j hj hji
      refine h _ (hS j hj) fun h' => hji ?_
      have := congrArg (Equiv.swap i k) h'
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    · intro h j hj hjk
      have := h _ (hS j hj) fun h' => hjk (by
        have := congrArg (Equiv.swap i k) h'
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this)
      rwa [Equiv.swap_apply_self] at this
  have h3 : ∑ k ∈ S, pr (E k) ≤ 1 := by
    unfold pr
    rw [← avgPerm_sum]
    refine (avgPerm_mono fun σ => ?_).trans avgPerm_one.le
    by_cases h : ∃ k ∈ S, E k σ
    · obtain ⟨k, hk, hkE⟩ := h
      rw [sum_eq_single_of_mem k hk, ite_eq_left hkE]
      intro l hl hlk
      rw [ite_eq_right]
      intro hlE
      exact lt_asymm (hkE l hl hlk) (hlE k hk hlk.symm)
    · push Not at h
      refine (sum_eq_zero fun k hk => ?_).trans_le zero_le_one
      rw [ite_eq_right (h k hk)]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul] at h3
  have h4 : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 ⟨i, hi⟩
  rw [le_div_iff₀ h4]
  linarith

/-- Every kick is the first one with probability `1 / M`. -/
theorem pr_zero (i : Fin (m + 1)) : pr (fun σ => (σ i : ℕ) = 0) = 1 / (m + 1) := by
  classical
  have h1 : ∀ k : Fin (m + 1), pr (fun σ => (σ k : ℕ) = 0) = pr fun σ => (σ i : ℕ) = 0 := by
    intro k
    refine Eq.trans (congrArg pr (funext fun σ => ?_))
      (pr_comp (fun σ => (σ i : ℕ) = 0) (Equiv.mulRight (Equiv.swap i k)))
    have : (Equiv.mulRight (Equiv.swap i k)) σ i = σ k := by
      change σ (Equiv.swap i k i) = σ k
      rw [Equiv.swap_apply_left]
    rw [this]
  have h3 : ∑ k, pr (fun σ : Equiv.Perm (Fin (m + 1)) => (σ k : ℕ) = 0) = 1 := by
    unfold pr
    rw [← avgPerm_sum]
    refine Eq.trans (congrArg avgPerm (funext fun σ => ?_)) avgPerm_one
    rw [sum_eq_single (σ.symm 0)]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro h
      exact hk (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
    · simp
  rw [sum_congr rfl fun k _ => h1 k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity)]
  linarith

theorem pr_not_zero {E : Equiv.Perm (Fin (m + 1)) → Prop} (i : Fin (m + 1)) (hE : ∀ σ, (σ i : ℕ) = 0 → E σ) :
    pr (fun σ => E σ ∧ (σ i : ℕ) ≠ 0) = pr E - 1 / (m + 1) := by
  rw [← pr_zero i, eq_sub_iff_add_eq]
  unfold pr
  rw [← avgPerm_add]
  refine congrArg avgPerm (funext fun σ => ?_)
  by_cases h : (σ i : ℕ) = 0
  · simp [h, hE σ h]
  · by_cases h' : E σ <;> simp [h, h']

/-! ### The theorem -/

/-- The mean for the negative kick `i`, if `S` contains `i` and otherwise only kicks at least as large. -/
theorem mean_le {a : Fin (m + 1) → ℝ} (ha : ∀ j, 0 < a j) {i : Fin (m + 1)} {S : Finset (Fin (m + 1))}
    (hi : i ∈ S) (hS : ∀ j ∈ S, a i ≤ a j) :
    avgPerm (fun σ => (crossings (posAt (oneNeg a i) σ) (Set.Ioi 0) : ℝ))
      ≤ (if #S = 1 then 1 else 2 / (#S : ℝ)) - 1 / (m + 1) := by
  classical
  set F : Equiv.Perm (Fin (m + 1)) → Prop := fun σ => ∀ j ∈ S, j ≠ i → σ i < σ j with hF
  have hNF : ∀ σ, Neg a i σ → F σ := fun σ h j hj hji => later_of_neg ha h hji (hS j hj)
  have h1 : avgPerm (fun σ => (crossings (posAt (oneNeg a i) σ) (Set.Ioi 0) : ℝ))
      ≤ pr (fun σ => Neg a i σ ∧ (σ i : ℕ) ≠ 0) + pr fun σ => Neg a i σ ∧ a i < ∑ j ∈ univ.erase i, a j := by
    unfold pr
    rw [← avgPerm_add]
    exact avgPerm_mono fun σ => (crossings_le ha).trans (le_of_eq (by congr))
  -- an event that contains `Neg` and all orders with the negative kick first
  have h2 : pr (fun σ => Neg a i σ ∧ (σ i : ℕ) ≠ 0) ≤ pr F - 1 / (m + 1) := by
    have hz : ∀ σ : Equiv.Perm (Fin (m + 1)), (σ i : ℕ) = 0 → F σ := fun σ h j _ hji => by
      rw [Fin.lt_def, h]
      refine Nat.pos_of_ne_zero fun h' => hji ?_
      exact σ.injective (Fin.ext (h'.trans h.symm))
    rw [← pr_not_zero i hz]
    exact pr_mono fun σ h => ⟨hNF σ h.1, h.2⟩
  have h3 : pr F ≤ 1 / #S := pr_first hi
  by_cases hc : #S = 1
  · rw [ite_eq_left hc]
    by_cases hv : a i < ∑ j ∈ univ.erase i, a j
    · -- the reversed order
      have h4 : pr (Neg a i) + pr (Neg a i) ≤ 1 := by
        have h6 : pr (Neg a i) = pr fun σ => Neg a i (σ.trans Fin.revPerm) := (pr_comp (Neg a i) ⟨fun σ => σ.trans Fin.revPerm, fun σ => σ.trans Fin.revPerm,
          fun σ => by ext j; simp, fun σ => by ext j; simp⟩).symm
        nth_rewrite 2 [h6]
        unfold pr
        rw [← avgPerm_add]
        refine (avgPerm_mono fun σ => ?_).trans avgPerm_one.le
        by_cases h : Neg a i σ
        · rw [ite_eq_left h, ite_eq_right (not_both ha hv.le h)]; norm_num
        · rw [ite_eq_right h]; split_ifs <;> norm_num
      have hz : ∀ σ : Equiv.Perm (Fin (m + 1)), (σ i : ℕ) = 0 → Neg a i σ := by
        intro σ h
        refine ⟨1, ?_⟩
        rw [posAt_oneNeg, h]
        have : rest a i σ 1 = 0 := sum_eq_zero fun j hj => by
          have h7 : (σ j : ℕ) ≠ 0 := fun h' =>
            ne_of_mem_erase hj (σ.injective (Fin.ext (h'.trans h.symm)))
          have h8 : (1 : ℝ) ≤ ((σ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h7
          rw [max_eq_right (by linarith), mul_zero]
        rw [this]
        have := ha i
        norm_num
        exact this
      have h5 := pr_not_zero (E := Neg a i) i hz
      have h6 : pr (fun σ => Neg a i σ ∧ a i < ∑ j ∈ univ.erase i, a j) ≤ pr (Neg a i) := pr_mono fun σ h => h.1
      linarith
    · have h4 : pr (fun σ => Neg a i σ ∧ a i < ∑ j ∈ univ.erase i, a j) = 0 := by
        unfold pr avgPerm
        rw [div_eq_zero_iff]
        exact Or.inl (sum_eq_zero fun σ _ => ite_eq_right fun h => hv h.2)
      have := pr_le_one F
      linarith
  · rw [ite_eq_right hc]
    have h4 : pr (fun σ => Neg a i σ ∧ a i < ∑ j ∈ univ.erase i, a j) ≤ pr F := pr_mono fun σ h => hNF σ h.1
    have h5 : (2 : ℝ) / #S = 1 / #S + 1 / #S := by ring
    linarith

/-- **One kick against all the others.** The sum over `i` of the mean number of changes of side, if the kick
`i` is the only negative one and the order of the `M = m + 1` kicks is uniformly random, is at most
`2 (1/2 + 1/3 + … + 1/M)`, for arbitrary positive magnitudes. -/
theorem graded_one (a : Fin (m + 1) → ℝ) (ha : ∀ j, 0 < a j) :
    ∑ i, avgPerm (fun σ => (crossings (posAt (oneNeg a i) σ) (Set.Ioi 0) : ℝ))
      ≤ 2 * ∑ s ∈ range m, 1 / ((s : ℝ) + 2) := by
  classical
  -- decreasing order
  set τ := Tuple.sort fun j => -a j with hτ
  have hanti : ∀ k l : Fin (m + 1), k ≤ l → a (τ l) ≤ a (τ k) := fun k l h =>
    neg_le_neg_iff.1 (Tuple.monotone_sort (fun j => -a j) h)
  rw [← Equiv.sum_comp τ]
  have h1 : ∀ k : Fin (m + 1), avgPerm (fun σ => (crossings (posAt (oneNeg a (τ k)) σ) (Set.Ioi 0) : ℝ))
      ≤ (if (k : ℕ) = 0 then 1 else 2 / ((k : ℝ) + 1)) - 1 / (m + 1) := by
    intro k
    have hc : #((Finset.Iic k).map τ.toEmbedding) = (k : ℕ) + 1 := by rw [card_map, Fin.card_Iic]
    have := mean_le ha (i := τ k) (S := (Finset.Iic k).map τ.toEmbedding)
      (mem_map_of_mem _ (mem_Iic.2 le_rfl)) (fun j hj => by
        obtain ⟨l, hl, rfl⟩ := mem_map.1 hj
        exact hanti l k (mem_Iic.1 hl))
    rw [hc] at this
    refine this.trans (le_of_eq ?_)
    push_cast
    simp
  refine (sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_succ]
  simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false]
  rw [Fin.sum_univ_eq_sum_range (fun s => 2 / (((s + 1 : ℕ) : ℝ) + 1)) m, mul_sum]
  have h2 : ((m + 1 : ℕ) : ℝ) * (1 / (m + 1)) = 1 := by push_cast; field_simp
  rw [h2, add_sub_cancel_left]
  refine sum_congr rfl fun s _ => ?_
  push_cast
  ring

end Graded

end Shepp
