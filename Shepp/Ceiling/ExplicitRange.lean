import Shepp.Ceiling.Explicit

/-!
# The range of the partial sums in a random order

For fixed numbers `w` with sum `T` and square sum `S`, put in random order, the mean of the maximum
minus the minimum of the partial sums is at most `√(2 T² + 4 S)`. The recursion is that of
Kac, Hunt and Dyson: if `T ≤ 0` the last number does not matter for the maximum, and if `T > 0` the
first one is always collected.
-/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

namespace Insertion

theorem ins_bijective' (r : Fin (n + 1)) :
    Function.Bijective (fun p : Fin (n + 1) × Equiv.Perm (Fin n) => ins p.1 r p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, τ⟩ ⟨i', τ'⟩ h
    have h' : ins i r τ = ins i' r τ' := h
    have hi : i = i' := by
      have h1 : ins i r τ i' = r := by rw [h']; exact ins_self i' r τ'
      exact (ins i r τ).injective ((ins_self i r τ).trans h1.symm)
    subst hi
    have hτ : τ = τ' := Equiv.ext fun j => by
      have := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (i.succAbove j)) h'
      simp only [ins_succAbove] at this
      exact Fin.succAbove_right_injective this
    rw [hτ]
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- The mean over all orders, by the index `i` that comes at the place `r`. -/
theorem avgPerm_ins' (r : Fin (n + 1)) (F : Equiv.Perm (Fin (n + 1)) → ℝ) :
    avgPerm F
      = (∑ i : Fin (n + 1), avgPerm fun τ : Equiv.Perm (Fin n) => F (ins i r τ)) / ((n : ℝ) + 1) := by
  unfold avgPerm
  rw [← (ins_bijective' r).sum_comp F, Fintype.sum_prod_type, ← Finset.sum_div, div_div,
    Nat.factorial_succ]
  push_cast
  ring

/-- The largest partial sum. -/
noncomputable def mx (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) : ℝ :=
  (range (n + 1)).sup' nonempty_range_add_one (pre w τ)

theorem pre_le_mx (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) {s : ℕ} (hs : s ≤ n) :
    pre w τ s ≤ mx w τ := le_sup' (pre w τ) (mem_range.2 (by omega))

theorem pre_zero (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) : pre w τ 0 = 0 := by simp [pre]

theorem pre_all (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) {s : ℕ} (hs : n ≤ s) :
    pre w τ s = ∑ j, w j := by
  unfold pre
  refine sum_congr rfl fun j _ => ?_
  rw [ite_eq_left ((τ j).2.trans_le hs), mul_one]

theorem mx_nonneg (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) : 0 ≤ mx w τ := by
  rw [← pre_zero w τ]; exact pre_le_mx w τ (Nat.zero_le n)

theorem pre_neg (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (s : ℕ) :
    pre (fun j => -w j) τ s = -pre w τ s := by
  unfold pre
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem pre_ins_last (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) {s : ℕ}
    (hs : s ≤ n) : pre w (ins i (Fin.last n) τ) s = pre (others w i) τ s := by
  unfold pre
  rw [Fin.sum_univ_succAbove _ i, ins_self, Fin.val_last, ite_eq_right (by omega), mul_zero,
    zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [ins_succAbove, Fin.succAbove_last]
  rfl

theorem pre_ins_zero (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (s : ℕ) :
    pre w (ins i 0 τ) (s + 1) = w i + pre (others w i) τ s := by
  unfold pre
  rw [Fin.sum_univ_succAbove _ i, ins_self, Fin.val_zero, ite_eq_left (by omega), mul_one]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [ins_succAbove, Fin.succAbove_zero, Fin.val_succ]
  simp only [others, Nat.add_lt_add_iff_right]

theorem avg_mx_le (w : Fin (n + 1) → ℝ) :
    avgPerm (mx w) ≤ (max (∑ j, w j) 0 + ∑ i, avgPerm (mx (others w i))) / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases le_or_gt (∑ j, w j) 0 with h | h
  · rw [max_eq_right h, zero_add, avgPerm_ins' (Fin.last n)]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => avgPerm_mono fun τ => ?_) hn.le
    refine sup'_le _ _ fun s hs => ?_
    have hs' : s ≤ n + 1 := by have := mem_range.1 hs; omega
    rcases Nat.lt_or_ge n s with h1 | h1
    · rw [pre_all w _ (by omega)]
      exact h.trans (mx_nonneg _ _)
    · rw [pre_ins_last w i τ h1]; exact pre_le_mx _ _ h1
  · rw [max_eq_left h.le, avgPerm_ins' 0, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hn.le
    rw [← avgPerm_const (n := n) (w i), ← avgPerm_add]
    refine avgPerm_mono fun τ => ?_
    refine sup'_le _ _ fun s hs => ?_
    have hs' : s ≤ n + 1 := by have := mem_range.1 hs; omega
    rcases Nat.eq_zero_or_pos s with rfl | h1
    · rw [pre_zero]
      have h2 := pre_ins_zero w i τ n
      rw [pre_all w _ le_rfl] at h2
      linarith [pre_le_mx (others w i) τ (le_refl n)]
    · obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      rw [pre_ins_zero]
      have := pre_le_mx (others w i) τ (show s ≤ n by omega)
      linarith

/-- Mean range of the partial sums. -/
noncomputable def rng (w : Fin n → ℝ) : ℝ := avgPerm (mx w) + avgPerm (mx fun j => -w j)

theorem rng_le_step (w : Fin (n + 1) → ℝ) :
    rng w ≤ (|∑ j, w j| + ∑ i, rng (others w i)) / ((n : ℝ) + 1) := by
  have h1 := avg_mx_le w
  have h2 := avg_mx_le fun j => -w j
  have h3 : max (∑ j, w j) 0 + max (∑ j, -w j) 0 = |∑ j, w j| := by
    rw [sum_neg_distrib]
    rcases le_total 0 (∑ j, w j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
  unfold rng
  rw [sum_add_distrib, ← h3]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← add_div]
  congr 1
  have : ∀ i, others (fun j => -w j) i = fun j => -others w i j := fun i => rfl
  simp only [this]
  ring

theorem rng_le (n : ℕ) : ∀ w : Fin n → ℝ,
    rng w ≤ √(2 * (∑ j, w j) ^ 2 + 4 * ∑ j, w j ^ 2) := by
  induction n with
  | zero =>
    intro w
    have h : ∀ (w : Fin 0 → ℝ) τ, mx w τ = 0 := fun w τ => by simp [mx, pre]
    have h2 : rng w = 0 := by
      unfold rng
      simp only [funext (h w), funext (h fun j => -w j), avgPerm_const, add_zero]
    rw [h2]; positivity
  | succ n ih =>
    intro w
    set T := ∑ j, w j with hT
    set S := ∑ j, w j ^ 2 with hS
    set f := √(2 * T ^ 2 + 4 * S) with hf
    have hS0 : 0 ≤ S := sum_nonneg fun j _ => sq_nonneg _
    have hf0 : 0 ≤ f := Real.sqrt_nonneg _
    have hf2 : f ^ 2 = 2 * T ^ 2 + 4 * S := Real.sq_sqrt (by positivity)
    have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (rng_le_step w).trans ?_
    rw [div_le_iff₀ (by linarith), ← hT]
    let a : Fin (n + 1) → ℝ := fun i =>
      2 * (∑ j, others w i j) ^ 2 + 4 * ∑ j, others w i j ^ 2
    have ha : ∀ i, a i = 2 * (T - w i) ^ 2 + 4 * (S - w i ^ 2) := fun i => by
      have h1 : T = w i + ∑ j, others w i j := Fin.sum_univ_succAbove w i
      have h2 : S = w i ^ 2 + ∑ j, others w i j ^ 2 := Fin.sum_univ_succAbove (fun j => w j ^ 2) i
      simp only [a]
      rw [h1, h2]; ring
    have ha0 : ∀ i, 0 ≤ a i := fun i => by simp only [a]; positivity
    have h1 : ∑ i, rng (others w i) ≤ ∑ i, √(a i) := sum_le_sum fun i _ => ih _
    have h2 : (∑ i, √(a i)) ^ 2 ≤ ((n : ℝ) + 1) * ∑ i, a i := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (n + 1)))) (f := fun i => √(a i))
      simp only [Real.sq_sqrt (ha0 _), card_univ, Fintype.card_fin] at this
      push_cast at this
      exact this
    have h3 : ∑ i, a i = ((n : ℝ) + 1) * f ^ 2 - (4 * T ^ 2 + 2 * S) := by
      have e : ∀ i, a i = (2 * T ^ 2 + 4 * S) - 4 * T * w i - 2 * w i ^ 2 := fun i => by
        rw [ha]; ring
      simp only [e, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← hT, ← hS, hf2]
      push_cast; ring
    have hTf : |T| * f ≤ 2 * T ^ 2 + S := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, sq_abs, hf2]
      nlinarith [sq_nonneg T, sq_nonneg S, sq_nonneg (T ^ 2)]
    have hTf2 : |T| ≤ f := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]; nlinarith [sq_nonneg T]
    have h4 : ∑ i, √(a i) ≤ ((n : ℝ) + 1) * f - |T| := by
      have h5 : 0 ≤ ((n : ℝ) + 1) * f - |T| := by nlinarith
      refine (pow_le_pow_iff_left₀ (sum_nonneg fun i _ => Real.sqrt_nonneg _) h5 two_ne_zero).1 ?_
      refine h2.trans ?_
      rw [h3]
      have h6 : ((n : ℝ) + 1) * (|T| * f) ≤ ((n : ℝ) + 1) * (2 * T ^ 2 + S) := by gcongr
      nlinarith [sq_nonneg |T|]
    linarith

end Insertion

end Shepp
