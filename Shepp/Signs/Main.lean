import Shepp.Signs.Walk
import Shepp.Signs.Sum
import Shepp.Signs.Perturb

/-!
# Random signs: the bound for every degree

For independent fair signs `a 0, …, a n` the mean number of different real zeros of
`a 0 + a 1 * x + … + a n * x ^ n` is at most `2 (H_{n+1} - 1)`, for every `n`.
-/

open Finset

namespace Shepp

open Signs

/-- The mean over all `2 ^ (n + 1)` sign vectors. -/
theorem signs_mean_le (n : ℕ) :
    (∑ e : Fin (n + 1) → Bool, ((realZeros fun j => sg (e j)).ncard : ℝ)) / 2 ^ (n + 1)
      ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) := by
  have h0 : ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1 = ∑ s ∈ range n, 1 / ((s : ℝ) + 2) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_add, div_one, add_sub_cancel_right]
    refine sum_congr rfl fun s _ => ?_
    push_cast
    ring
  rw [h0]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : ∀ e : Fin 1 → Bool, (realZeros (n := 0) fun j => sg (e j)) = ∅ := fun e => by
      ext x
      simp only [realZeros, Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, pow_zero, mul_one,
        add_zero, Set.mem_empty_iff_false, iff_false]
      unfold sg
      split_ifs <;> norm_num
    simp [h]
  have key := signs_le hn (η := 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) (by positivity)
    (C := (∑ s ∈ range n, 1 / ((s : ℝ) + 2)) / 2) fun b hb hnear => by
      have h1 := meanPass_near le_rfl hb hnear
      have h2 := sum_U_le n
      linarith
  linarith

/-- **Random signs.** For coefficients `±1`, independent and fair, the expected number of different real zeros
of a polynomial of degree `n` is at most `2 (1/2 + 1/3 + … + 1/(n+1))`. -/
theorem expectedZeros_signLaw_le (n : ℕ) :
    expectedZeros signLaw n ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) := by
  rw [expectedZeros_signLaw]
  exact signs_mean_le n

end Shepp
