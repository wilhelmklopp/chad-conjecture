import Shepp.Ceiling.Basic
import Shepp.Ceiling.Coupling

/-! # Comparison when one entry is not small -/

open MeasureTheory Finset
namespace Shepp

variable {m N : ℕ}

namespace Insertion

variable {n : ℕ}

/-- `field_simp`, then `ring` if something is left. -/
local macro "fsr" : tactic => `(tactic| first | (field_simp; ring) | field_simp | ring)

theorem abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg]
  exact (abs_add_le a (-b)).trans_eq (by rw [abs_neg])

theorem cbrt_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ c ^ 3) : x ^ (1 / 3 : ℝ) ≤ c := by
  calc x ^ (1 / 3 : ℝ) ≤ (c ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hx h (by norm_num)
    _ = c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
      norm_num

/-! ### Averages over permutations -/

theorem avgPerm_mono {F G : Equiv.Perm (Fin n) → ℝ} (h : ∀ σ, F σ ≤ G σ) :
    avgPerm F ≤ avgPerm G := by
  unfold avgPerm
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => h σ) (Nat.cast_nonneg _)

theorem avgPerm_const (c : ℝ) : avgPerm (fun _ : Equiv.Perm (Fin n) => c) = c := by
  unfold avgPerm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp

theorem avgPerm_add (F G : Equiv.Perm (Fin n) → ℝ) :
    avgPerm (fun σ => F σ + G σ) = avgPerm F + avgPerm G := by
  unfold avgPerm
  rw [Finset.sum_add_distrib, add_div]

theorem avgPerm_const_mul (c : ℝ) (F : Equiv.Perm (Fin n) → ℝ) :
    avgPerm (fun σ => c * F σ) = c * avgPerm F := by
  unfold avgPerm
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avgPerm_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℝ) :
    avgPerm (fun τ => ∑ x ∈ s, f x τ) = ∑ x ∈ s, avgPerm (f x) := by
  unfold avgPerm
  rw [Finset.sum_comm, Finset.sum_div]

/-! ### Inserting one index into a permutation of the others -/

/-- The permutation that puts `i` at place `r` and the other indices in the order `τ`. -/
def ins (i r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' i).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' r).symm)

theorem ins_self (i r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) : ins i r τ i = r := by
  simp [ins]

theorem ins_succAbove (i r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    ins i r τ (i.succAbove j) = r.succAbove (τ j) := by
  simp [ins]

theorem ins_bijective (i : Fin (n + 1)) :
    Function.Bijective (fun p : Fin (n + 1) × Equiv.Perm (Fin n) => ins i p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, τ⟩ ⟨r', τ'⟩ h
    have h' : ins i r τ = ins i r' τ' := h
    have hr : r = r' := by
      have := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ i) h'
      simpa only [ins_self] using this
    subst hr
    have hτ : τ = τ' := Equiv.ext fun j => by
      have := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (i.succAbove j)) h'
      simp only [ins_succAbove] at this
      exact Fin.succAbove_right_injective this
    rw [hτ]
  · simp [Fintype.card_perm, Nat.factorial_succ]

theorem sum_perm_eq (i : Fin (n + 1)) (F : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, F σ = ∑ τ : Equiv.Perm (Fin n), ∑ r : Fin (n + 1), F (ins i r τ) :=
  ((ins_bijective i).sum_comp F).symm.trans (Fintype.sum_prod_type_right _)

theorem avgPerm_ins (i : Fin (n + 1)) (F : Equiv.Perm (Fin (n + 1)) → ℝ) :
    avgPerm F
      = avgPerm (fun τ : Equiv.Perm (Fin n) => (∑ r : Fin (n + 1), F (ins i r τ)) / ((n : ℝ) + 1)) := by
  unfold avgPerm
  rw [sum_perm_eq i F, ← Finset.sum_div, div_div, Nat.factorial_succ]
  push_cast
  ring

theorem succAbove_val (r : Fin (n + 1)) (t : Fin n) :
    ((r.succAbove t : Fin (n + 1)) : ℕ) = if (t : ℕ) < r then (t : ℕ) else t + 1 := by
  by_cases h : (t : ℕ) < r
  · rw [ite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simpa using h))]
    simp
  · rw [ite_eq_right h, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simpa using not_lt.1 h))]
    simp

/-- The linear form of an inserted permutation, in terms of the permutation of the others. -/
theorem lin_ins (v : Fin (n + 1) → ℝ) (i r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    ((n : ℝ) + 2) * lin v (wt (ins i r τ))
      = v i * (2 * ((r : ℕ) : ℝ) - n) + ((n : ℝ) + 1) * lin (others v i) (wt τ)
        + ∑ j, others v i j * (if (τ j : ℕ) < (r : ℕ) then (-1 : ℝ) else 1) := by
  have h1 : ((n : ℝ) + 2) * (v i * wt (ins i r τ) i) = v i * (2 * ((r : ℕ) : ℝ) - n) := by
    simp only [wt, ins_self]
    push_cast
    fsr
  have h2 : ∀ j : Fin n, ((n : ℝ) + 2) * (v (i.succAbove j) * wt (ins i r τ) (i.succAbove j))
      = ((n : ℝ) + 1) * (others v i j * wt τ j)
        + others v i j * (if (τ j : ℕ) < (r : ℕ) then (-1 : ℝ) else 1) := by
    intro j
    simp only [wt, others, ins_succAbove, succAbove_val]
    split_ifs <;> push_cast <;> fsr
  have e : lin v (wt (ins i r τ)) = v i * wt (ins i r τ) i
      + ∑ j, v (i.succAbove j) * wt (ins i r τ) (i.succAbove j) := Fin.sum_univ_succAbove _ i
  rw [e, mul_add, h1, Finset.mul_sum, add_assoc]
  congr 1
  show _ = ((n : ℝ) + 1) * ∑ j, others v i j * wt τ j + _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => h2 j

/-! ### The maximal partial sum in a random order -/

/-- Dyadic chaining: a partial sum is a sum of at most one dyadic block per level. -/
theorem dyadic (F : ℕ → ℝ) (n : ℕ) : ∀ L k s : ℕ, s < 2 ^ L → k * 2 ^ L + s ≤ n →
    |F (k * 2 ^ L + s) - F (k * 2 ^ L)| ≤ ∑ l ∈ range L, √(∑ j ∈ range (n + 1),
      (if (j + 1) * 2 ^ l ≤ n then (1 : ℝ) else 0) * (F ((j + 1) * 2 ^ l) - F (j * 2 ^ l)) ^ 2) := by
  intro L
  induction L with
  | zero =>
    intro k s hs _
    have hs0 : s = 0 := by simpa using hs
    subst hs0
    simp
  | succ L ih =>
    intro k s hs hn
    rw [Finset.sum_range_succ]
    have e1 : k * 2 ^ (L + 1) = (2 * k) * 2 ^ L := by ring
    rcases lt_or_ge s (2 ^ L) with h | h
    · have h0 := ih (2 * k) s h (by rw [← e1]; exact hn)
      rw [← e1] at h0
      exact h0.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    · obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le h
      have hs' : s' < 2 ^ L := by
        rw [pow_succ] at hs
        omega
      have e2 : k * 2 ^ (L + 1) + (2 ^ L + s') = (2 * k + 1) * 2 ^ L + s' := by ring
      rw [e2] at hn ⊢
      rw [e1]
      have h1 := ih (2 * k + 1) s' hs' hn
      have hle : (2 * k + 1) * 2 ^ L ≤ n := le_trans (Nat.le_add_right _ _) hn
      have h2 : |F ((2 * k + 1) * 2 ^ L) - F (2 * k * 2 ^ L)| ≤ √(∑ j ∈ range (n + 1),
          (if (j + 1) * 2 ^ L ≤ n then (1 : ℝ) else 0)
            * (F ((j + 1) * 2 ^ L) - F (j * 2 ^ L)) ^ 2) := by
        apply Real.abs_le_sqrt
        have hmem : 2 * k ∈ range (n + 1) := by
          rw [Finset.mem_range]
          have h3 : 2 * k + 1 ≤ (2 * k + 1) * 2 ^ L := Nat.le_mul_of_pos_right _ (by positivity)
          omega
        have h4 := Finset.single_le_sum (f := fun j => (if (j + 1) * 2 ^ L ≤ n then (1 : ℝ) else 0)
            * (F ((j + 1) * 2 ^ L) - F (j * 2 ^ L)) ^ 2)
          (fun j _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)) hmem
        simp only [hle, ↓reduceIte, one_mul] at h4
        exact h4
      calc |F ((2 * k + 1) * 2 ^ L + s') - F (2 * k * 2 ^ L)|
          = |(F ((2 * k + 1) * 2 ^ L + s') - F ((2 * k + 1) * 2 ^ L))
              + (F ((2 * k + 1) * 2 ^ L) - F (2 * k * 2 ^ L))| := by congr 1; ring
        _ ≤ |F ((2 * k + 1) * 2 ^ L + s') - F ((2 * k + 1) * 2 ^ L)|
              + |F ((2 * k + 1) * 2 ^ L) - F (2 * k * 2 ^ L)| := abs_add_le _ _
        _ ≤ _ := add_le_add h1 h2

/-- Sum of the entries placed before `s`. -/
def pre (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (s : ℕ) : ℝ :=
  ∑ j, w j * (if (τ j : ℕ) < s then (1 : ℝ) else 0)

/-- Sum of the squares of the dyadic block sums at level `l`. -/
def blk (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (l : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (if (k + 1) * 2 ^ l ≤ n then (1 : ℝ) else 0)
    * (pre w τ ((k + 1) * 2 ^ l) - pre w τ (k * 2 ^ l)) ^ 2

/-- Indicator that two places lie in the same dyadic block at level `l`. -/
def ker (n l : ℕ) (s t : Fin n) : ℝ :=
  ∑ k ∈ range (n + 1), (if (k + 1) * 2 ^ l ≤ n then (1 : ℝ) else 0)
    * ((if k * 2 ^ l ≤ (s : ℕ) ∧ (s : ℕ) < (k + 1) * 2 ^ l then (1 : ℝ) else 0)
      * (if k * 2 ^ l ≤ (t : ℕ) ∧ (t : ℕ) < (k + 1) * 2 ^ l then (1 : ℝ) else 0))

theorem blk_nonneg (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (l : ℕ) : 0 ≤ blk w τ l := by
  unfold blk
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)

theorem pre_sub (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (k l : ℕ) :
    pre w τ ((k + 1) * 2 ^ l) - pre w τ (k * 2 ^ l)
      = ∑ j, w j * (if k * 2 ^ l ≤ (τ j : ℕ) ∧ (τ j : ℕ) < (k + 1) * 2 ^ l then (1 : ℝ) else 0) := by
  have hAB : k * 2 ^ l ≤ (k + 1) * 2 ^ l := Nat.mul_le_mul_right _ (Nat.le_succ k)
  unfold pre
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub]
  congr 1
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem blk_eq (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (l : ℕ) :
    blk w τ l = ∑ x, ∑ x', w x * w x' * ker n l (τ x) (τ x') := by
  unfold blk ker
  simp_rw [pre_sub, sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem ker_nonneg (l : ℕ) (s t : Fin n) : 0 ≤ ker n l s t := by
  unfold ker
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs <;> norm_num

theorem ker_le_one (l : ℕ) (s t : Fin n) : ker n l s t ≤ 1 := by
  unfold ker
  calc _ ≤ ∑ k ∈ range (n + 1), (if k = (s : ℕ) / 2 ^ l then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : k * 2 ^ l ≤ (s : ℕ) ∧ (s : ℕ) < (k + 1) * 2 ^ l
        · have hks : k = (s : ℕ) / 2 ^ l := (Nat.div_eq_of_lt_le hk.1 hk.2).symm
          rw [ite_eq_left hks]
          split_ifs <;> norm_num
        · rw [ite_eq_right hk]
          split_ifs <;> norm_num
    _ ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num

theorem perm_two_transitive {x x' y y' : Fin n} (hx : x ≠ x') (hy : y ≠ y') :
    ∃ π : Equiv.Perm (Fin n), π y = x ∧ π y' = x' := by
  refine ⟨Equiv.swap (Equiv.swap y x y') x' * Equiv.swap y x, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hx
    intro h
    exact hy ((Equiv.swap y x).injective ((Equiv.swap_apply_left y x).trans h))
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- Second moment of a quadratic form in a random order, for a kernel with values in `[0, 1]`. -/
theorem perm_second_moment (K : Fin n → Fin n → ℝ) (h0 : ∀ s t, 0 ≤ K s t)
    (h1 : ∀ s t, K s t ≤ 1) (w : Fin n → ℝ) :
    avgPerm (fun τ => ∑ x, ∑ x', w x * w x' * K (τ x) (τ x'))
      ≤ ∑ x, w x ^ 2 + (∑ x, w x) ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A : Fin n → Fin n → ℝ,
      ∀ x x', A x x' = avgPerm (fun τ => K (τ x) (τ x')) := ⟨_, fun _ _ => rfl⟩
  have hA0 : ∀ x x', 0 ≤ A x x' := fun x x' => by
    have := avgPerm_mono (F := fun _ : Equiv.Perm (Fin n) => (0 : ℝ))
      (G := fun τ => K (τ x) (τ x')) (fun τ => h0 _ _)
    rw [avgPerm_const] at this
    rw [hA]
    exact this
  have hA1 : ∀ x x', A x x' ≤ 1 := fun x x' => by
    have := avgPerm_mono (F := fun τ : Equiv.Perm (Fin n) => K (τ x) (τ x'))
      (G := fun _ => (1 : ℝ)) (fun τ => h1 _ _)
    rw [avgPerm_const] at this
    rw [hA]
    exact this
  have hsum : avgPerm (fun τ => ∑ x, ∑ x', w x * w x' * K (τ x) (τ x'))
      = ∑ x, ∑ x', w x * w x' * A x x' := by
    rw [avgPerm_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [avgPerm_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [avgPerm_const_mul, hA]
  obtain ⟨κ, hκ0, hκ1, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧ ∀ x x', x ≠ x' → A x x' = κ := by
    by_cases hex : ∃ y y' : Fin n, y ≠ y'
    · obtain ⟨y, y', hy⟩ := hex
      refine ⟨A y y', hA0 _ _, hA1 _ _, fun x x' hx => ?_⟩
      obtain ⟨π, hπ1, hπ2⟩ := perm_two_transitive hx hy
      rw [hA, hA]
      unfold avgPerm
      refine congrArg (· / (n.factorial : ℝ)) ?_
      refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun τ => ?_
      simp [Equiv.Perm.mul_apply, hπ1, hπ2]
    · push Not at hex
      exact ⟨0, le_rfl, zero_le_one, fun x x' hx => absurd (hex x x') hx⟩
  rw [hsum]
  have hsplit : ∑ x, ∑ x', w x * w x' * A x x'
      = κ * (∑ x, w x) ^ 2 + ∑ x, w x ^ 2 * (A x x - κ) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : w x ^ 2 * (A x x - κ)
        = ∑ x', if x' = x then w x * w x' * (A x x' - κ) else 0 := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      ring
    rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x' _ => ?_
    by_cases hx : x' = x
    · subst hx
      rw [ite_eq_left rfl]
      ring
    · rw [ite_eq_right hx, hκ x x' (Ne.symm hx)]
      ring
  rw [hsplit]
  have h3 : ∑ x, w x ^ 2 * (A x x - κ) ≤ ∑ x, w x ^ 2 := Finset.sum_le_sum fun x _ => by
    have : A x x - κ ≤ 1 := by linarith [hA1 x x]
    nlinarith [sq_nonneg (w x)]
  have h4 : κ * (∑ x, w x) ^ 2 ≤ (∑ x, w x) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hκ1
  linarith

/-- A bound for all partial sums in the order `τ`, with a bounded mean. -/
theorem exists_max_bound (w : Fin n → ℝ) (L : ℕ) (hL : n < 2 ^ L) :
    ∃ M : Equiv.Perm (Fin n) → ℝ, (∀ τ (s : ℕ), s ≤ n → |pre w τ s| ≤ M τ) ∧
      avgPerm M ≤ (L : ℝ) * ((∑ x, w x ^ 2 + (∑ x, w x) ^ 2 + 1) / 2) := by
  refine ⟨fun τ => ∑ l ∈ range L, √(blk w τ l), fun τ s hs => ?_, ?_⟩
  · have h := dyadic (pre w τ) n L 0 s (lt_of_le_of_lt hs hL) (by simpa using hs)
    have h0 : pre w τ 0 = 0 := by simp [pre]
    rw [zero_mul, zero_add, h0, sub_zero] at h
    exact h
  · rw [avgPerm_sum]
    have hl : ∀ l ∈ range L, avgPerm (fun τ => √(blk w τ l))
        ≤ (∑ x, w x ^ 2 + (∑ x, w x) ^ 2 + 1) / 2 := by
      intro l _
      have h2 : avgPerm (fun τ => blk w τ l) ≤ ∑ x, w x ^ 2 + (∑ x, w x) ^ 2 := by
        have := perm_second_moment (ker n l) (ker_nonneg l) (ker_le_one l) w
        simpa only [blk_eq] using this
      have h3 : avgPerm (fun τ => √(blk w τ l))
          ≤ avgPerm (fun τ => 2⁻¹ * blk w τ l + 2⁻¹) := avgPerm_mono fun τ => by
        have hb := blk_nonneg w τ l
        nlinarith [Real.sq_sqrt hb, sq_nonneg (√(blk w τ l) - 1)]
      rw [avgPerm_add, avgPerm_const_mul, avgPerm_const] at h3
      linarith
    calc _ ≤ ∑ _l ∈ range L, (∑ x, w x ^ 2 + (∑ x, w x) ^ 2 + 1) / 2 := Finset.sum_le_sum hl
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### The uniform law on `[-1, 1]` against a grid -/

theorem unif_real_eq {A : Set ℝ} (hA : MeasurableSet A) :
    unif.real A = 2⁻¹ * ∫ x in (-1 : ℝ)..1, A.indicator (fun _ => (1 : ℝ)) x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc,
    integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_restrict_apply hA,
    measureReal_def, measureReal_def, unif, smul_apply, Measure.restrict_apply hA,
    smul_eq_mul, ENNReal.toReal_mul]
  simp

/-- The fraction of grid points in an interval is at most the uniform measure of a slightly larger
interval. -/
theorem grid_le (n : ℕ) (a y c : ℝ) :
    (∑ r : Fin (n + 1),
        if |a * ((2 * ((r : ℕ) : ℝ) - n) / (n + 1)) + y| < c then (1 : ℝ) else 0) / (n + 1)
      ≤ unif.real {U | |a * U + y| < c + |a| / (n + 1)} := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmeas : MeasurableSet {U : ℝ | |a * U + y| < c + |a| / (n + 1)} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [unif_real_eq hmeas]
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ,
      f = Set.indicator {U : ℝ | |a * U + y| < c + |a| / (n + 1)} (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  rw [← hf]
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, ∀ k, α k = -1 + 2 * k / (n + 1) :=
    ⟨fun k => -1 + 2 * k / (n + 1), fun _ => rfl⟩
  have hI : ∀ s t : ℝ, IntegrableOn f (Set.Ioc s t) volume := fun s t => by
    rw [hf]
    exact (integrable_const (μ := volume.restrict (Set.Ioc s t)) (1 : ℝ)).indicator hmeas
  have hint : ∀ k, IntervalIntegrable f volume (α k) (α (k + 1)) := fun k => ⟨hI _ _, hI _ _⟩
  have hα1 : ∀ k, α (k + 1) = α k + 2 / (n + 1) := fun k => by
    rw [hα, hα]
    push_cast
    ring
  have hsum : ∑ k ∈ range (n + 1), ∫ x in α k..α (k + 1), f x = ∫ x in (-1 : ℝ)..1, f x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hint k)]
    have e0 : α 0 = -1 := by
      rw [hα]
      simp
    have e1 : α (n + 1) = 1 := by
      rw [hα]
      push_cast
      rw [mul_div_assoc, div_self hn.ne']
      norm_num
    rw [e0, e1]
  have key : ∀ k : ℕ,
      (if |a * ((2 * (k : ℝ) - n) / (n + 1)) + y| < c then (1 : ℝ) else 0) * (2 / (n + 1))
        ≤ ∫ x in α k..α (k + 1), f x := by
    intro k
    have hle : α k ≤ α (k + 1) := by
      rw [hα1]
      linarith [div_pos (two_pos : (0 : ℝ) < 2) hn]
    by_cases hk : |a * ((2 * (k : ℝ) - n) / (n + 1)) + y| < c
    · rw [ite_eq_left hk, one_mul]
      have hx : (2 * (k : ℝ) - n) / (n + 1) = α k + 1 / (n + 1) := by
        rw [hα]
        fsr
      have hEq : Set.EqOn f (fun _ => (1 : ℝ)) (Set.uIcc (α k) (α (k + 1))) := by
        intro U hU
        rw [Set.uIcc_of_le hle, Set.mem_Icc, hα1] at hU
        have hd : |U - (2 * (k : ℝ) - n) / (n + 1)| ≤ 1 / (n + 1) := by
          rw [hx, abs_le]
          constructor <;>
            linarith [hU.1, hU.2, (by ring : (2 : ℝ) / (n + 1) = 1 / (n + 1) + 1 / (n + 1))]
        have hmem : U ∈ {U : ℝ | |a * U + y| < c + |a| / (n + 1)} := by
          show |a * U + y| < c + |a| / (n + 1)
          calc |a * U + y|
              = |(a * ((2 * (k : ℝ) - n) / (n + 1)) + y)
                  + a * (U - (2 * (k : ℝ) - n) / (n + 1))| := by congr 1; ring
            _ ≤ |a * ((2 * (k : ℝ) - n) / (n + 1)) + y|
                  + |a * (U - (2 * (k : ℝ) - n) / (n + 1))| := abs_add_le _ _
            _ < c + |a| * (1 / (n + 1)) := by
                rw [abs_mul]
                exact add_lt_add_of_lt_of_le hk (mul_le_mul_of_nonneg_left hd (abs_nonneg a))
            _ = c + |a| / (n + 1) := by ring
        rw [hf, Set.indicator_of_mem hmem]
      rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul,
        mul_one, hα1]
      apply le_of_eq
      ring
    · rw [ite_eq_right hk, zero_mul]
      refine intervalIntegral.integral_nonneg hle fun U _ => ?_
      rw [hf]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) U
  rw [div_le_iff₀ hn, Fin.sum_univ_eq_sum_range
    (fun k : ℕ => if |a * ((2 * (k : ℝ) - n) / (n + 1)) + y| < c then (1 : ℝ) else 0) (n + 1),
    ← hsum]
  have h2 := Finset.sum_le_sum (fun k (_ : k ∈ range (n + 1)) => key k)
  rw [← Finset.sum_mul] at h2
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k ∈ range (n + 1),
      (if |a * ((2 * (k : ℝ) - n) / (n + 1)) + y| < c then (1 : ℝ) else 0) := ⟨_, rfl⟩
  rw [← hS] at h2 ⊢
  have h3 : S = 2⁻¹ * (S * (2 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) := by field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hn.le

theorem thick_le {a : ℝ} (ha : a ≠ 0) (y h : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    unif.real {U | |a * U + y| < h + δ} ≤ unif.real {U | |a * U + y| < h} + δ / |a| := by
  obtain ⟨B, hB⟩ : ∃ B : Set ℝ, B = (fun U => a * U) ⁻¹' ((fun w => w + y) ⁻¹'
      (Set.Ico h (h + δ) ∪ Set.Ioc (-(h + δ)) (-h))) := ⟨_, rfl⟩
  have hsub : {U | |a * U + y| < h + δ} ⊆ {U | |a * U + y| < h} ∪ B := by
    intro U hU
    have hU' : |a * U + y| < h + δ := hU
    by_cases h1 : |a * U + y| < h
    · exact Or.inl h1
    · right
      rw [hB]
      show a * U + y ∈ Set.Ico h (h + δ) ∪ Set.Ioc (-(h + δ)) (-h)
      rw [not_lt] at h1
      rw [abs_lt] at hU'
      rcases le_abs'.1 h1 with h2 | h2
      · exact Or.inr ⟨by linarith [hU'.1], h2⟩
      · exact Or.inl ⟨h2, hU'.2⟩
  have hBm : unif B ≤ ENNReal.ofReal (δ / |a|) := by
    refine (unif_le _).trans ?_
    rw [hB, Real.volume_preimage_mul_left ha, measure_preimage_add_right]
    calc 2⁻¹ * (ENNReal.ofReal |a⁻¹| * volume (Set.Ico h (h + δ) ∪ Set.Ioc (-(h + δ)) (-h)))
        ≤ 2⁻¹ * (ENNReal.ofReal |a⁻¹| * (ENNReal.ofReal δ + ENNReal.ofReal δ)) := by
          gcongr
          refine (measure_union_le _ _).trans (le_of_eq ?_)
          rw [Real.volume_Ico, Real.volume_Ioc]
          congr 2 <;> ring
      _ = ENNReal.ofReal (δ / |a|) := by
          rw [← ENNReal.ofReal_add hδ hδ, ← ENNReal.ofReal_mul (abs_nonneg _),
            show (2⁻¹ : ENNReal) = ENNReal.ofReal 2⁻¹ by simp,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          rw [abs_inv]
          fsr
  calc unif.real {U | |a * U + y| < h + δ}
      ≤ unif.real ({U | |a * U + y| < h} ∪ B) := measureReal_mono hsub
    _ ≤ unif.real {U | |a * U + y| < h} + unif.real B := measureReal_union_le _ _
    _ ≤ _ := by
        have : unif.real B ≤ δ / |a| := ENNReal.toReal_le_of_le_ofReal (by positivity) hBm
        linarith

theorem psi_eq {a : ℝ} (ha : a ≠ 0) (y h : ℝ) :
    unif.real {U | |a * U + y| < h}
      = (2 * |a|)⁻¹ * volume.real ({z | |z - y| ≤ |a|} ∩ Set.Ioo (-h) h) := by
  have hA : MeasurableSet {U : ℝ | |a * U + y| < h} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hset : {U : ℝ | |a * U + y| < h} ∩ Set.Icc (-1) 1
      = (fun U => a * U) ⁻¹' ((fun w => w + y) ⁻¹' ({z | |z - y| ≤ |a|} ∩ Set.Ioo (-h) h)) := by
    ext U
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_preimage, Set.mem_Ioo,
      add_sub_cancel_right]
    rw [abs_mul, mul_le_iff_le_one_right (abs_pos.2 ha), abs_lt, abs_le]
    tauto
  rw [measureReal_def, measureReal_def, unif, smul_apply, Measure.restrict_apply hA, hset,
    Real.volume_preimage_mul_left ha, measure_preimage_add_right, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, mul_inv,
    show (2⁻¹ : ENNReal).toReal = (2⁻¹ : ℝ) by simp]
  ring

/-- For one order of the other entries: the place of the entry `i` is uniform on a grid. -/
theorem tau_abs (n : ℕ) {a : ℝ} (ha : a ≠ 0) (Y h B : ℝ) (hh : 0 ≤ h) (hB0 : 0 ≤ B)
    (X E : Fin (n + 1) → ℝ) (hE : ∀ r, |E r| ≤ B)
    (hX : ∀ r : Fin (n + 1),
      ((n : ℝ) + 2) * X r = a * (2 * ((r : ℕ) : ℝ) - n) + ((n : ℝ) + 1) * Y + E r) :
    (∑ r : Fin (n + 1), if |X r| < h then (1 : ℝ) else 0) / ((n : ℝ) + 1)
      ≤ unif.real {U | |a * U + Y| < h} + (h + B) / (((n : ℝ) + 1) * |a|) + 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha' : 0 < |a| := abs_pos.2 ha
  have hane : |a| ≠ 0 := ha'.ne'
  have step1 : (∑ r : Fin (n + 1), if |X r| < h then (1 : ℝ) else 0) / ((n : ℝ) + 1)
      ≤ (∑ r : Fin (n + 1), if |a * ((2 * ((r : ℕ) : ℝ) - n) / (n + 1)) + Y|
          < h + (h + B) / ((n : ℝ) + 1) then (1 : ℝ) else 0) / ((n : ℝ) + 1) := by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) hn.le
    by_cases hr : |X r| < h
    · have key : |a * ((2 * ((r : ℕ) : ℝ) - n) / (n + 1)) + Y| < h + (h + B) / ((n : ℝ) + 1) := by
        have e2 : ((n : ℝ) + 1) * (a * ((2 * ((r : ℕ) : ℝ) - n) / (n + 1)) + Y)
            = ((n : ℝ) + 2) * X r - E r := by
          rw [hX r]
          fsr
        have e3 : |((n : ℝ) + 1) * (a * ((2 * ((r : ℕ) : ℝ) - n) / (n + 1)) + Y)|
            < ((n : ℝ) + 1) * (h + (h + B) / ((n : ℝ) + 1)) := by
          rw [e2]
          calc |((n : ℝ) + 2) * X r - E r| ≤ |((n : ℝ) + 2) * X r| + |E r| := abs_sub_le' _ _
            _ < ((n : ℝ) + 2) * h + B := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
              exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr (by positivity)) (hE r)
            _ = ((n : ℝ) + 1) * (h + (h + B) / ((n : ℝ) + 1)) := by fsr
        rw [abs_mul, abs_of_pos hn] at e3
        exact lt_of_mul_lt_mul_left e3 hn.le
      rw [ite_eq_left hr, ite_eq_left key]
    · rw [ite_eq_right hr]
      split_ifs <;> norm_num
  refine step1.trans ?_
  refine (grid_le n a Y (h + (h + B) / ((n : ℝ) + 1))).trans ?_
  have hδ : 0 ≤ (h + B) / ((n : ℝ) + 1) + |a| / ((n : ℝ) + 1) := by positivity
  have h5 := thick_le ha Y h hδ
  have e : h + ((h + B) / ((n : ℝ) + 1) + |a| / ((n : ℝ) + 1))
      = h + (h + B) / ((n : ℝ) + 1) + |a| / ((n : ℝ) + 1) := by ring
  rw [e] at h5
  refine h5.trans (le_of_eq ?_)
  rw [add_assoc]
  congr 1
  fsr

/-! ### Independent uniform variables -/

theorem measurable_lin (b : Fin N → ℝ) : Measurable (lin b) := by
  show Measurable (fun u : Fin N → ℝ => ∑ j, b j * u j)
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)

/-- Changing the signs of some coordinates preserves the law. -/
theorem mp_flip (p : Fin N → Prop) [DecidablePred p] :
    MeasurePreserving
      (fun (u : Fin N → ℝ) k => (if p k then (Neg.neg : ℝ → ℝ) else id) (u k)) (cube N) (cube N) :=
  measurePreserving_pi (fun _ : Fin N => unif) (fun _ : Fin N => unif)
    (f := fun k => if p k then (Neg.neg : ℝ → ℝ) else id) (fun k => by
      split_ifs
      · exact Measure.measurePreserving_neg unif
      · exact MeasurePreserving.id unif)

/-- The law of `∑ v j * u j` does not depend on the signs of `v`. -/
theorem cube_sign (v : Fin N → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (cube N).real {u | lin v u ∈ S} = (cube N).real {u | lin (fun j => |v j|) u ∈ S} := by
  have hmp := mp_flip (N := N) (fun k => v k < 0)
  have hm : MeasurableSet {u : Fin N → ℝ | lin (fun j => |v j|) u ∈ S} :=
    (measurable_lin _) hS
  rw [← hmp.measureReal_preimage hm.nullMeasurableSet]
  congr 1
  ext u
  have e : lin (fun j => |v j|)
      (fun k => (if v k < 0 then (Neg.neg : ℝ → ℝ) else id) (u k)) = lin v u := by
    unfold lin
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    by_cases hj : v j < 0
    · rw [ite_eq_left hj, abs_of_neg hj]
      simp
    · rw [ite_eq_right hj, abs_of_nonneg (not_lt.1 hj)]
      simp
  show lin v u ∈ S ↔ lin (fun j => |v j|)
    (fun k => (if v k < 0 then (Neg.neg : ℝ → ℝ) else id) (u k)) ∈ S
  rw [e]

theorem ae_abs_le_one (j : Fin N) : ∀ᵐ u ∂(cube N), |u j| ≤ 1 := by
  have h1 : ∀ᵐ x ∂unif, |x| ≤ 1 := by
    refine Measure.ae_smul_measure ?_ _
    exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => abs_le.2 hx
  exact (measurePreserving_eval (fun _ : Fin N => unif) j).quasiMeasurePreserving.ae h1

theorem integrable_mul_coord (j l : Fin N) :
    Integrable (fun u : Fin N → ℝ => u j * u l) (cube N) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    ((measurable_pi_apply j).mul (measurable_pi_apply l)).aestronglyMeasurable ?_
  filter_upwards [ae_abs_le_one j, ae_abs_le_one l] with u hj hl
  rw [Real.norm_eq_abs, abs_mul]
  calc |u j| * |u l| ≤ 1 * 1 := mul_le_mul hj hl (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem integral_mul_coord_eq_zero {j l : Fin N} (h : j ≠ l) :
    ∫ u, u j * u l ∂(cube N) = 0 := by
  have hmp := mp_flip (N := N) (fun k => k = j)
  have hg : AEStronglyMeasurable (fun u : Fin N → ℝ => u j * u l)
      (Measure.map (fun (u : Fin N → ℝ) k => (if k = j then (Neg.neg : ℝ → ℝ) else id) (u k))
        (cube N)) :=
    ((measurable_pi_apply j).mul (measurable_pi_apply l)).aestronglyMeasurable
  have e := integral_map hmp.measurable.aemeasurable hg
  rw [hmp.map_eq] at e
  have hpt : ∀ u : Fin N → ℝ,
      (if j = j then (Neg.neg : ℝ → ℝ) else id) (u j) * (if l = j then (Neg.neg : ℝ → ℝ) else id) (u l)
        = -(u j * u l) := by
    intro u
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm h)]
    simp
  have e2 : ∫ u, u j * u l ∂(cube N) = ∫ u, -(u j * u l) ∂(cube N) :=
    e.trans (integral_congr_ae (Filter.Eventually.of_forall hpt))
  rw [integral_neg] at e2
  linarith

theorem lin_sq_eq (b : Fin N → ℝ) (u : Fin N → ℝ) :
    (lin b u) ^ 2 = ∑ j, ∑ l, b j * b l * (u j * u l) := by
  unfold lin
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem integrable_lin_sq (b : Fin N → ℝ) : Integrable (fun u => (lin b u) ^ 2) (cube N) := by
  have e : (fun u : Fin N → ℝ => (lin b u) ^ 2)
      = fun u => ∑ j, ∑ l, b j * b l * (u j * u l) := funext (lin_sq_eq b)
  rw [e]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    (integrable_mul_coord j l).const_mul _

theorem integral_lin_sq_le (b : Fin N → ℝ) : ∫ u, (lin b u) ^ 2 ∂(cube N) ≤ ∑ j, b j ^ 2 := by
  have e : (fun u : Fin N → ℝ => (lin b u) ^ 2)
      = fun u => ∑ j, ∑ l, b j * b l * (u j * u l) := funext (lin_sq_eq b)
  rw [e, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    (integrable_mul_coord j l).const_mul _]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => (integrable_mul_coord j l).const_mul _,
    Finset.sum_eq_single j]
  · rw [integral_const_mul]
    have h1 : ∫ u, u j * u j ∂(cube N) ≤ 1 := by
      have h2 := integral_mono_ae (integrable_mul_coord j j) (integrable_const (1 : ℝ))
        (by
          filter_upwards [ae_abs_le_one j] with u hu
          rw [← abs_mul_abs_self]
          nlinarith [abs_nonneg (u j)])
      simpa using h2
    nlinarith [sq_nonneg (b j)]
  · intro l _ hl
    rw [integral_const_mul, integral_mul_coord_eq_zero (Ne.symm hl), mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem cube_cheb (b : Fin N → ℝ) {c : ℝ} (hc : 0 < c) :
    (cube N).real {u | c ≤ (lin b u) ^ 2} ≤ (∑ j, b j ^ 2) / c := by
  rw [le_div_iff₀ hc, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun u => sq_nonneg _)
    (integrable_lin_sq b) c).trans (integral_lin_sq_le b)

/-! ### Comparison of the two models for the other entries -/

/-- Smoothing by the entry `i`: a comparison on intervals of half-length `|v i|` gives a comparison
with an error proportional to `|∑ v j|`. -/
theorem avg_psi_le (hn : 1 ≤ n) (v : Fin (n + 1) → ℝ) (hv : ∀ j, v j ≠ 0) (i : Fin (n + 1))
    (Δ : ℝ)
    (hΔ : ∀ z : ℝ, |z| < |∑ j, v j| → avgPerm (fun τ : Equiv.Perm (Fin n) =>
        if z - |v i| ≤ lin (others v i) (wt τ) ∧ lin (others v i) (wt τ) ≤ z + |v i|
          then (1 : ℝ) else 0)
      ≤ (cube n).real {u | z - |v i| ≤ lin (others v i) u ∧ lin (others v i) u ≤ z + |v i|} + Δ) :
    avgPerm (fun τ : Equiv.Perm (Fin n) =>
        unif.real {U | |v i * U + lin (others v i) (wt τ)| < |∑ j, v j|})
      ≤ PC v + |∑ j, v j| * Δ / |v i| := by
  have hb : ∀ j, 0 < |v j| := fun j => abs_pos.2 (hv j)
  have hPC : PC v = ∫ x in Set.Ioo (-|∑ j, v j|) |∑ j, v j|, dens (fun j => |v j|) x := by
    rw [← prob_eq_integral_dens (b := fun j => |v j|) hb measurableSet_Ioo,
      ← cube_sign v measurableSet_Ioo]
    unfold PC
    congr 1
    ext u
    exact (abs_lt (a := lin v u) (b := |∑ j, v j|))
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = |∑ j, v j| := ⟨_, rfl⟩
  rw [← hh] at hΔ hPC ⊢
  have hh0 : 0 ≤ h := by rw [hh]; exact abs_nonneg _
  have hvi : 0 < |v i| := hb i
  have hvne : |v i| ≠ 0 := hvi.ne'
  have hm : ∀ y : ℝ, MeasurableSet {z : ℝ | |z - y| ≤ |v i|} := fun y =>
    measurableSet_le (by fun_prop) measurable_const
  have h1 : ∀ τ : Equiv.Perm (Fin n), unif.real {U | |v i * U + lin (others v i) (wt τ)| < h}
      = (2 * |v i|)⁻¹ * ∫ z in Set.Ioo (-h) h,
          (if |z - lin (others v i) (wt τ)| ≤ |v i| then (1 : ℝ) else 0) := by
    intro τ
    rw [psi_eq (hv i)]
    congr 1
    have e : (fun z : ℝ => if |z - lin (others v i) (wt τ)| ≤ |v i| then (1 : ℝ) else 0)
        = Set.indicator {z : ℝ | |z - lin (others v i) (wt τ)| ≤ |v i|} (fun _ => (1 : ℝ)) := by
      funext z
      by_cases hz : |z - lin (others v i) (wt τ)| ≤ |v i|
      · rw [ite_eq_left hz, Set.indicator_of_mem
          (s := {z : ℝ | |z - lin (others v i) (wt τ)| ≤ |v i|}) hz]
      · rw [ite_eq_right hz, Set.indicator_of_notMem
          (s := {z : ℝ | |z - lin (others v i) (wt τ)| ≤ |v i|}) hz]
    rw [e, integral_indicator (hm _), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply (hm _)]
  have hind : ∀ τ : Equiv.Perm (Fin n), Integrable
      (fun z : ℝ => if |z - lin (others v i) (wt τ)| ≤ |v i| then (1 : ℝ) else 0)
      (volume.restrict (Set.Ioo (-h) h)) := by
    intro τ
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Measurable.ite (hm _) measurable_const measurable_const).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    split_ifs <;> norm_num
  have h2 : avgPerm (fun τ : Equiv.Perm (Fin n) =>
        unif.real {U | |v i * U + lin (others v i) (wt τ)| < h})
      = (2 * |v i|)⁻¹ * ∫ z in Set.Ioo (-h) h, avgPerm (fun τ : Equiv.Perm (Fin n) =>
          if |z - lin (others v i) (wt τ)| ≤ |v i| then (1 : ℝ) else 0) := by
    rw [show (fun τ : Equiv.Perm (Fin n) =>
        unif.real {U | |v i * U + lin (others v i) (wt τ)| < h})
      = fun τ => (2 * |v i|)⁻¹ * ∫ z in Set.Ioo (-h) h,
          (if |z - lin (others v i) (wt τ)| ≤ |v i| then (1 : ℝ) else 0) from funext h1,
      avgPerm_const_mul]
    congr 1
    unfold avgPerm
    rw [integral_div, integral_finsetSum _ fun τ _ => hind τ]
  have h3 : ∀ z ∈ Set.Ioo (-h) h, avgPerm (fun τ : Equiv.Perm (Fin n) =>
        if |z - lin (others v i) (wt τ)| ≤ |v i| then (1 : ℝ) else 0)
      ≤ 2 * |v i| * dens (fun j => |v j|) z + Δ := by
    intro z hz
    have e1 : avgPerm (fun τ : Equiv.Perm (Fin n) =>
          if |z - lin (others v i) (wt τ)| ≤ |v i| then (1 : ℝ) else 0)
        = avgPerm (fun τ : Equiv.Perm (Fin n) =>
          if z - |v i| ≤ lin (others v i) (wt τ) ∧ lin (others v i) (wt τ) ≤ z + |v i|
            then (1 : ℝ) else 0) :=
      congrArg avgPerm (funext fun τ => if_congr (by
        rw [abs_le]
        constructor <;> intro hq <;> constructor <;> linarith [hq.1, hq.2]) rfl rfl)
    have e2 : (cube n).real
          {u | z - |v i| ≤ lin (others v i) u ∧ lin (others v i) u ≤ z + |v i|}
        = 2 * |v i| * dens (fun j => |v j|) z := by
      have hd := dens_eq hn (b := fun j => |v j|) hb i z
      have e3 := cube_sign (others v i) (S := Set.Icc (z - |v i|) (z + |v i|)) measurableSet_Icc
      have e4 : (cube n).real {u : Fin n → ℝ |
            lin (fun j => |others v i j|) u ∈ Set.Icc (z - |v i|) (z + |v i|)}
          = (cube n).real {u | |z - lin (others (fun j => |v j|) i) u| ≤ |v i|} := by
        congr 1
        ext u
        show z - |v i| ≤ lin (others (fun j => |v j|) i) u
            ∧ lin (others (fun j => |v j|) i) u ≤ z + |v i|
          ↔ |z - lin (others (fun j => |v j|) i) u| ≤ |v i|
        rw [abs_le]
        constructor <;> intro hq <;> constructor <;> linarith [hq.1, hq.2]
      have e5 : (cube n).real {u | |z - lin (others (fun j => |v j|) i) u| ≤ |v i|}
          = 2 * |v i| * dens (fun j => |v j|) z := by
        rw [hd]
        show _ = 2 * |v i| * (_ / (2 * |v i|))
        field_simp
      exact (e3.trans e4).trans e5
    rw [e1, ← e2]
    exact hΔ z (abs_lt.2 hz)
  have hLint : IntegrableOn (fun z : ℝ => avgPerm (fun τ : Equiv.Perm (Fin n) =>
      if |z - lin (others v i) (wt τ)| ≤ |v i| then (1 : ℝ) else 0)) (Set.Ioo (-h) h) :=
    (integrable_finsetSum _ fun τ _ => hind τ).div_const _
  have hdint : IntegrableOn (fun z : ℝ => 2 * |v i| * dens (fun j => |v j|) z)
      (Set.Ioo (-h) h) :=
    ((integrable_dens (b := fun j => |v j|) hb).const_mul (2 * |v i|)).integrableOn
  have hcint : IntegrableOn (fun _ : ℝ => Δ) (Set.Ioo (-h) h) :=
    integrable_const (μ := volume.restrict (Set.Ioo (-h) h)) Δ
  have h4 := setIntegral_mono_on hLint (hdint.add hcint) measurableSet_Ioo h3
  have h5 : ∫ z in Set.Ioo (-h) h, (2 * |v i| * dens (fun j => |v j|) z + Δ)
      = 2 * |v i| * PC v + 2 * h * Δ := by
    rw [integral_add hdint hcint, integral_const_mul, ← hPC, setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring
  rw [h2]
  calc (2 * |v i|)⁻¹ * ∫ z in Set.Ioo (-h) h, avgPerm (fun τ : Equiv.Perm (Fin n) =>
          if |z - lin (others v i) (wt τ)| ≤ |v i| then (1 : ℝ) else 0)
      ≤ (2 * |v i|)⁻¹ * (2 * |v i| * PC v + 2 * h * Δ) := by
        rw [← h5]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = PC v + h * Δ / |v i| := by fsr

/-- The comparison on intervals of half-length `|a|` for the other entries. -/
theorem delta_le (hn : 1 ≤ n) (w : Fin n → ℝ) (hw : ∀ j, w j ≠ 0) (a θ : ℝ)
    (hd1 : 3 / 4 ≤ a ^ 2 + ∑ j, w j ^ 2) (hd2 : a ^ 2 + ∑ j, w j ^ 2 ≤ 1)
    (hT : |a + ∑ j, w j| ≤ 1 / 4) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hθ : θ ^ 24 * ((n : ℝ) + 1) = 1) (z : ℝ) (hz : |z| ≤ 1 / 4) :
    avgPerm (fun τ : Equiv.Perm (Fin n) =>
        if z - |a| ≤ lin w (wt τ) ∧ lin w (wt τ) ≤ z + |a| then (1 : ℝ) else 0)
      ≤ (cube n).real {u | z - |a| ≤ lin w u ∧ lin w u ≤ z + |a|}
        + 12 * (θ ^ 8 + |a| * θ ^ 6) := by
  have hy : 0 < ∑ j, w j ^ 2 :=
    Finset.sum_pos (fun j _ => by have := hw j; positivity) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hc := cube_cheb w (c := 1 / 5) (by norm_num)
  have IL : avgPerm (fun τ : Equiv.Perm (Fin n) =>
        if z - |a| ≤ lin w (wt τ) ∧ lin w (wt τ) ≤ z + |a| then (1 : ℝ) else 0)
      ≤ (cube n).real {u | z - |a| ≤ lin w u ∧ lin w u ≤ z + |a|}
        + 4 * ((1 + (∑ j, w j) ^ 2 / ∑ j, w j ^ 2) / n) ^ (1 / 3 : ℝ) := by
    refine le_trans (le_of_eq ?_) (interval_le hn w hw (z - |a|) (z + |a|))
    exact congrArg avgPerm (funext fun τ => by split_ifs <;> rfl)
  obtain ⟨y, hydef⟩ : ∃ y, y = ∑ j, w j ^ 2 := ⟨_, rfl⟩
  obtain ⟨T0, hT0def⟩ : ∃ T0, T0 = ∑ j, w j := ⟨_, rfl⟩
  rw [← hydef] at hy hd1 hd2 hc IL
  rw [← hT0def] at hT IL
  have ha1 : |a| ≤ 1 := (sq_le_one_iff_abs_le_one a).1 (by linarith)
  have ha0 := abs_nonneg a
  have hT0 : T0 ^ 2 ≤ 25 / 16 := by
    have h1 : |T0| ≤ 5 / 4 := by
      rw [abs_le] at hT ha1 ⊢
      constructor <;> linarith [hT.1, hT.2, ha1.1, ha1.2]
    rw [← sq_abs]
    nlinarith [abs_nonneg T0]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp4 : θ ^ 24 = 1 / ((n : ℝ) + 1) := eq_div_of_mul_eq (by positivity) hθ
  have hinv : 1 / (n : ℝ) ≤ 2 * θ ^ 24 := by
    rw [hp4, div_le_iff₀ (by positivity)]
    have e : 2 * (1 / ((n : ℝ) + 1)) * n = 2 * n / (n + 1) := by ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have hθ8 : 0 ≤ θ ^ 8 := by positivity
  have hθ6 : 0 < θ ^ 6 := by positivity
  have hX0 : 0 ≤ (1 + T0 ^ 2 / y) / n := by positivity
  rcases le_or_gt (1 / 4) y with hy4 | hy4
  · have hX : (1 + T0 ^ 2 / y) / n ≤ (3 * θ ^ 8) ^ 3 := by
      have h1 : T0 ^ 2 / y ≤ 25 / 4 := by
        rw [div_le_iff₀ hy]
        nlinarith
      calc (1 + T0 ^ 2 / y) / n = (1 + T0 ^ 2 / y) * (1 / n) := by ring
        _ ≤ (1 + 25 / 4) * (2 * θ ^ 24) := by gcongr
        _ ≤ (3 * θ ^ 8) ^ 3 := by
          have e : (3 * θ ^ 8) ^ 3 = 27 * θ ^ 24 := by ring
          rw [e]
          linarith [pow_pos hθ0 24]
    have h6 := cbrt_le hX0 (by positivity) hX
    linarith [mul_nonneg ha0 hθ6.le]
  · have ha7 : 7 / 10 ≤ |a| := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [sq_abs a]
    have ha7' := mul_le_mul_of_nonneg_right ha7 hθ6.le
    rcases lt_or_ge (θ ^ 6) y with hy6 | hy6
    · have hX : (1 + T0 ^ 2 / y) / n ≤ (2 * θ ^ 6) ^ 3 := by
        have h1 : T0 ^ 2 / y ≤ (25 / 16) / θ ^ 6 := div_le_div₀ (by norm_num) hT0 hθ6 hy6.le
        have h2 : θ ^ 24 ≤ θ ^ 18 := pow_le_pow_of_le_one hθ0.le hθ1 (by norm_num)
        calc (1 + T0 ^ 2 / y) / n = (1 + T0 ^ 2 / y) * (1 / n) := by ring
          _ ≤ (1 + (25 / 16) / θ ^ 6) * (2 * θ ^ 24) := by gcongr
          _ = 2 * θ ^ 24 + 25 / 8 * θ ^ 18 := by fsr
          _ ≤ (2 * θ ^ 6) ^ 3 := by
            have e : (2 * θ ^ 6) ^ 3 = 8 * θ ^ 18 := by ring
            rw [e]
            linarith [pow_pos hθ0 18]
      have h6 := cbrt_le hX0 (by positivity) hX
      linarith
    · have hcover : (1 : ℝ) ≤ (cube n).real {u | z - |a| ≤ lin w u ∧ lin w u ≤ z + |a|}
          + (cube n).real {u | 1 / 5 ≤ (lin w u) ^ 2} := by
        have huniv : (Set.univ : Set (Fin n → ℝ))
            ⊆ {u | z - |a| ≤ lin w u ∧ lin w u ≤ z + |a|} ∪ {u | 1 / 5 ≤ (lin w u) ^ 2} := by
          intro u _
          by_cases hu : z - |a| ≤ lin w u ∧ lin w u ≤ z + |a|
          · exact Or.inl hu
          · right
            show 1 / 5 ≤ (lin w u) ^ 2
            rw [abs_le] at hz
            rcases not_and_or.1 hu with h | h
            · rw [not_le] at h
              have h' : lin w u < -(9 / 20) := by linarith [hz.2]
              nlinarith
            · rw [not_le] at h
              have h' : 9 / 20 < lin w u := by linarith [hz.1]
              nlinarith
        calc (1 : ℝ) = (cube n).real Set.univ := by simp
          _ ≤ (cube n).real ({u | z - |a| ≤ lin w u ∧ lin w u ≤ z + |a|}
                ∪ {u | 1 / 5 ≤ (lin w u) ^ 2}) := measureReal_mono huniv
          _ ≤ _ := measureReal_union_le _ _
      have havg : avgPerm (fun τ : Equiv.Perm (Fin n) =>
          if z - |a| ≤ lin w (wt τ) ∧ lin w (wt τ) ≤ z + |a| then (1 : ℝ) else 0) ≤ 1 := by
        have h7 := avgPerm_mono (F := fun τ : Equiv.Perm (Fin n) =>
            if z - |a| ≤ lin w (wt τ) ∧ lin w (wt τ) ≤ z + |a| then (1 : ℝ) else 0)
          (G := fun _ => (1 : ℝ)) (fun τ => by split_ifs <;> norm_num)
        rwa [avgPerm_const] at h7
      have e : y / (1 / 5) = 5 * y := by ring
      rw [e] at hc
      linarith

theorem log_bound (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ^ 24 * ((n : ℝ) + 1) = 1) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) * θ ^ 3 ≤ 8 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 n := ⟨_, rfl⟩
  rw [← hk]
  have hkn : 2 ^ k ≤ n := by
    rw [hk]
    exact Nat.pow_log_le_self 2 (by omega)
  have h1 : k + 1 ≤ 8 * 2 ^ (k / 8) := by
    have h0 : k / 8 < 2 ^ (k / 8) := Nat.lt_two_pow_self
    omega
  have h2 : (2 ^ (k / 8)) ^ 8 ≤ n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hkn
  have h2' : ((2 : ℝ) ^ (k / 8)) ^ 8 ≤ (n : ℝ) + 1 := by
    have h3 : (((2 ^ (k / 8)) ^ 8 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    push_cast at h3
    linarith
  have h3 : ((2 : ℝ) ^ (k / 8) * θ ^ 3) ^ 8 ≤ 1 := by
    calc ((2 : ℝ) ^ (k / 8) * θ ^ 3) ^ 8 = ((2 : ℝ) ^ (k / 8)) ^ 8 * θ ^ 24 := by ring
      _ ≤ ((n : ℝ) + 1) * θ ^ 24 := by gcongr
      _ = 1 := by linarith
  have h4 : (2 : ℝ) ^ (k / 8) * θ ^ 3 ≤ 1 :=
    (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 h3
  have h1' : ((k + 1 : ℕ) : ℝ) ≤ 8 * 2 ^ (k / 8) := by exact_mod_cast h1
  calc ((k + 1 : ℕ) : ℝ) * θ ^ 3 ≤ 8 * 2 ^ (k / 8) * θ ^ 3 := by gcongr
    _ = 8 * (2 ^ (k / 8) * θ ^ 3) := by ring
    _ ≤ 8 := by linarith

/-- The bound, with `θ = m ^ (-1/24)`. -/
theorem main_bound (hn : 1 ≤ n) (v : Fin (n + 1) → ℝ) (hv : ∀ j, v j ≠ 0)
    (h1 : 3 / 4 ≤ ∑ j, v j ^ 2) (h2 : ∑ j, v j ^ 2 ≤ 1) (hT : |∑ j, v j| ≤ 1 / 4)
    (i : Fin (n + 1)) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθ : θ ^ 24 * ((n : ℝ) + 1) = 1) :
    PD v ≤ PC v + 35 * (|∑ j, v j| * (θ ^ 8 / |v i| + θ ^ 6) + θ ^ 21 / |v i|) := by
  have hsum : ∑ j, v j = v i + ∑ j, others v i j := Fin.sum_univ_succAbove v i
  have hsq : ∑ j, v j ^ 2 = v i ^ 2 + ∑ j, others v i j ^ 2 :=
    Fin.sum_univ_succAbove (fun j => v j ^ 2) i
  have hw0 : ∀ j, others v i j ≠ 0 := fun j => hv _
  have ha : 0 < |v i| := abs_pos.2 (hv i)
  have hane : |v i| ≠ 0 := ha.ne'
  have hq0 : 0 ≤ ∑ j, others v i j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have ha1 : |v i| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith)
  have hq : ∑ j, others v i j ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v i)]
  have hT0 : |∑ j, others v i j| ≤ 5 / 4 := by
    rw [hsum] at hT
    rw [abs_le] at hT ha1 ⊢
    constructor <;> linarith [hT.1, hT.2, ha1.1, ha1.2]
  have hT0sq : (∑ j, others v i j) ^ 2 ≤ 25 / 16 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (∑ j, others v i j)]
  obtain ⟨M, hM, hMavg⟩ := exists_max_bound (others v i) (Nat.log 2 n + 1)
    (Nat.lt_pow_succ_log_self (by norm_num) n)
  have hL := log_bound hn hθ0 hθ
  have hM0 : ∀ τ, 0 ≤ M τ := fun τ => (abs_nonneg _).trans (hM τ 0 (Nat.zero_le _))
  have hτ : ∀ τ : Equiv.Perm (Fin n),
      (∑ r : Fin (n + 1), if |lin v (wt (ins i r τ))| < |∑ j, v j| then (1 : ℝ) else 0)
          / ((n : ℝ) + 1)
        ≤ unif.real {U | |v i * U + lin (others v i) (wt τ)| < |∑ j, v j|}
          + (|∑ j, v j| + (5 / 4 + 2 * M τ)) / (((n : ℝ) + 1) * |v i|) + 1 / ((n : ℝ) + 1) := by
    intro τ
    refine tau_abs n (hv i) (lin (others v i) (wt τ)) |∑ j, v j| (5 / 4 + 2 * M τ)
      (abs_nonneg _) (by linarith [hM0 τ]) (fun r => lin v (wt (ins i r τ)))
      (fun r => ∑ j, others v i j * (if (τ j : ℕ) < (r : ℕ) then (-1 : ℝ) else 1))
      (fun r => ?_) (fun r => lin_ins v i r τ)
    have e : ∑ j, others v i j * (if (τ j : ℕ) < (r : ℕ) then (-1 : ℝ) else 1)
        = ∑ j, others v i j - 2 * pre (others v i) τ r := by
      unfold pre
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [e]
    have h3 := hM τ r (Nat.lt_succ_iff.1 r.2)
    calc |∑ j, others v i j - 2 * pre (others v i) τ r|
        ≤ |∑ j, others v i j| + |2 * pre (others v i) τ r| := abs_sub_le' _ _
      _ ≤ 5 / 4 + 2 * M τ := by
        rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith
  have hPD : PD v = avgPerm (fun τ : Equiv.Perm (Fin n) =>
      (∑ r : Fin (n + 1), if |lin v (wt (ins i r τ))| < |∑ j, v j| then (1 : ℝ) else 0)
        / ((n : ℝ) + 1)) := by
    unfold PD
    refine (avgPerm_ins i _).trans (congrArg avgPerm (funext fun τ => ?_))
    show _ / _ = _ / _
    refine congrArg₂ _ (Finset.sum_congr rfl fun r _ => ?_) rfl
    split_ifs <;> rfl
  have hmono : avgPerm (fun τ : Equiv.Perm (Fin n) =>
        (∑ r : Fin (n + 1), if |lin v (wt (ins i r τ))| < |∑ j, v j| then (1 : ℝ) else 0)
          / ((n : ℝ) + 1))
      ≤ avgPerm (fun τ : Equiv.Perm (Fin n) =>
        unif.real {U | |v i * U + lin (others v i) (wt τ)| < |∑ j, v j|}
          + (2 / (((n : ℝ) + 1) * |v i|) * M τ
            + ((|∑ j, v j| + 5 / 4) / (((n : ℝ) + 1) * |v i|) + 1 / ((n : ℝ) + 1)))) :=
    avgPerm_mono fun τ => (hτ τ).trans (le_of_eq (by ring))
  rw [avgPerm_add, avgPerm_add, avgPerm_const_mul, avgPerm_const] at hmono
  have hΨ := avg_psi_le hn v hv i (12 * (θ ^ 8 + |v i| * θ ^ 6)) (fun z hz =>
    delta_le hn (others v i) hw0 (v i) θ (by rw [← hsq]; exact h1) (by rw [← hsq]; exact h2)
      (by rw [← hsum]; exact hT) hθ0 hθ1 hθ z (hz.le.trans hT))
  have hΨ' : avgPerm (fun τ : Equiv.Perm (Fin n) =>
        unif.real {U | |v i * U + lin (others v i) (wt τ)| < |∑ j, v j|})
      ≤ PC v + 12 * (|∑ j, v j| * (θ ^ 8 / |v i| + θ ^ 6)) :=
    hΨ.trans (le_of_eq (by fsr))
  have hA : avgPerm M ≤ 2 * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have h3 : (∑ x, others v i x ^ 2 + (∑ x, others v i x) ^ 2 + 1) / 2 ≤ 2 := by linarith
    have h4 : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have he : θ ^ 24 = ((n : ℝ) + 1)⁻¹ := eq_inv_of_mul_eq_one_left hθ
  have hI0 : 0 < |v i|⁻¹ := inv_pos.2 ha
  have hI1 : 1 ≤ |v i|⁻¹ := (one_le_inv₀ ha).2 ha1
  have ht21 : 0 ≤ θ ^ 21 := by positivity
  have h2421 : θ ^ 24 ≤ θ ^ 21 := pow_le_pow_of_le_one hθ0.le hθ1 (by norm_num)
  have hc2 : 2 / (((n : ℝ) + 1) * |v i|) = 2 * θ ^ 24 * |v i|⁻¹ := by
    rw [he]
    fsr
  have hc1 : (|∑ j, v j| + 5 / 4) / (((n : ℝ) + 1) * |v i|) + 1 / ((n : ℝ) + 1)
      = (|∑ j, v j| + 5 / 4) * θ ^ 24 * |v i|⁻¹ + θ ^ 24 := by
    rw [he]
    fsr
  rw [hc2, hc1] at hmono
  have hG1 : 0 ≤ |∑ j, v j| * (θ ^ 8 / |v i| + θ ^ 6) := by positivity
  have hdiv : θ ^ 21 / |v i| = θ ^ 21 * |v i|⁻¹ := div_eq_mul_inv _ _
  have hG2 : 0 ≤ θ ^ 21 * |v i|⁻¹ := by positivity
  have q1 : 2 * θ ^ 24 * |v i|⁻¹ * avgPerm M ≤ 32 * (θ ^ 21 * |v i|⁻¹) := by
    calc 2 * θ ^ 24 * |v i|⁻¹ * avgPerm M
        ≤ 2 * θ ^ 24 * |v i|⁻¹ * (2 * ((Nat.log 2 n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = 4 * (((Nat.log 2 n + 1 : ℕ) : ℝ) * θ ^ 3) * (θ ^ 21 * |v i|⁻¹) := by ring
      _ ≤ 4 * 8 * (θ ^ 21 * |v i|⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) hG2
      _ = 32 * (θ ^ 21 * |v i|⁻¹) := by ring
  have q2 : (|∑ j, v j| + 5 / 4) * θ ^ 24 * |v i|⁻¹ ≤ 3 / 2 * (θ ^ 21 * |v i|⁻¹) := by
    calc (|∑ j, v j| + 5 / 4) * θ ^ 24 * |v i|⁻¹ ≤ 3 / 2 * θ ^ 21 * |v i|⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) h2421 (by positivity) (by norm_num)) hI0.le
      _ = 3 / 2 * (θ ^ 21 * |v i|⁻¹) := by ring
  have q3 : θ ^ 24 ≤ θ ^ 21 * |v i|⁻¹ := h2421.trans (le_mul_of_one_le_right ht21 hI1)
  rw [hPD, hdiv]
  linarith

end Insertion

open Insertion in
theorem exists_insertion_bound : ∃ C : ℝ, ∀ (m : ℕ) (v : Fin m → ℝ), 1 ≤ m → (∀ j, v j ≠ 0) →
    3 / 4 ≤ ∑ j, v j ^ 2 → ∑ j, v j ^ 2 ≤ 1 → |∑ j, v j| ≤ 1 / 4 → ∀ i,
    PD v ≤ PC v + C * (|∑ j, v j| * ((m : ℝ) ^ (-(1 / 3) : ℝ) / |v i| + (m : ℝ) ^ (-(1 / 4) : ℝ))
      + (m : ℝ) ^ (-(7 / 8) : ℝ) / |v i|) := by
  refine ⟨35, fun m v hm hv h1 h2 hT i => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp at h1 hT
    nlinarith [abs_le.1 hT]
  · have hm0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 24) : ℝ) := ⟨_, rfl⟩
    have hθ0 : 0 < θ := hθdef ▸ Real.rpow_pos_of_pos hm0 _
    have hθ1 : θ ≤ 1 :=
      hθdef ▸ Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by norm_num)
    have hpow : ∀ k : ℕ, θ ^ k = ((n + 1 : ℕ) : ℝ) ^ (-((k : ℝ) / 24)) := fun k => by
      rw [hθdef, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
      congr 1
      ring
    have e8 : θ ^ 8 = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) := by
      rw [hpow 8]
      congr 1
      norm_num
    have e6 : θ ^ 6 = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4) : ℝ) := by
      rw [hpow 6]
      congr 1
      norm_num
    have e21 : θ ^ 21 = ((n + 1 : ℕ) : ℝ) ^ (-(7 / 8) : ℝ) := by
      rw [hpow 21]
      congr 1
      norm_num
    have hθ : θ ^ 24 * ((n : ℝ) + 1) = 1 := by
      have e : (-(((24 : ℕ) : ℝ) / 24)) = (-1 : ℝ) := by norm_num
      rw [hpow 24, e, Real.rpow_neg_one]
      push_cast
      exact inv_mul_cancel₀ (by positivity)
    have h := main_bound hn v hv h1 h2 hT i θ hθ0 hθ1 hθ
    rw [e8, e6, e21] at h
    exact h

end Shepp
