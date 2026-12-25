import Shepp.Gauss.Pair

/-!
# The two bounds for the powers

For `p l = x ^ l` and `q l = y ^ l`, `0 ≤ l ≤ n`, the number `|p|² |q|² / ⟨p, q⟩²` is at most
`1 + sinh² (w - u)` if `x = tanh u` and `y = tanh w`, and at most `cosh (n (s - t))` if
`x = exp (-s)` and `y = exp (-t)`.
-/

open Finset

namespace Shepp.Gauss

variable {n : ℕ}

/-- The vector of powers. -/
def pw (n : ℕ) (x : ℝ) : Fin (n + 1) → ℝ := fun l => x ^ (l : ℕ)

theorem lin_pw (a : Fin (n + 1) → ℝ) (x : ℝ) : lin (pw n x) a = ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) :=
  rfl

theorem dot_pw (x y : ℝ) : ∑ j, pw n x j * pw n y j = ∑ l ∈ range (n + 1), (x * y) ^ l := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => (x * y) ^ l)]
  exact sum_congr rfl fun j _ => (mul_pow x y _).symm

theorem dot_pw_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < ∑ j, pw n x j * pw n y j := by
  rw [dot_pw, sum_range_succ']
  have : 0 ≤ ∑ k ∈ range n, (x * y) ^ (k + 1) := sum_nonneg fun k _ => by positivity
  simp only [pow_zero]
  linarith

/-- The bound away from `1`. -/
theorem dot_tanh (u w : ℝ) :
    (∑ j, pw n (Real.tanh u) j * pw n (Real.tanh u) j)
        * (∑ j, pw n (Real.tanh w) j * pw n (Real.tanh w) j)
      ≤ (1 + Real.sinh (w - u) ^ 2) * (∑ j, pw n (Real.tanh u) j * pw n (Real.tanh w) j) ^ 2 := by
  simp only [dot_pw]
  set x := Real.tanh u with hx
  set y := Real.tanh w with hy
  have hxy : (1 - x * y) ^ 2 = (1 + Real.sinh (w - u) ^ 2) * ((1 - x * x) * (1 - y * y)) := by
    have h1 := Real.cosh_sq u
    have h2 := Real.cosh_sq w
    have c1 := (Real.cosh_pos u).ne'
    have c2 := (Real.cosh_pos w).ne'
    have e1 : 1 - x * x = 1 / Real.cosh u ^ 2 := by
      rw [hx, Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
    have e2 : 1 - y * y = 1 / Real.cosh w ^ 2 := by
      rw [hy, Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
    have e3 : 1 - x * y = Real.cosh (w - u) / (Real.cosh u * Real.cosh w) := by
      rw [hx, hy, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_sub]
      field_simp
    have h3 := Real.cosh_sq (w - u)
    rw [e1, e2, e3, div_pow, h3]
    field_simp
    ring
  have hx1 : 0 < 1 - x * x := by
    have := Real.tanh_sq_lt_one u
    rw [← hx] at this; nlinarith
  have hy1 : 0 < 1 - y * y := by
    have := Real.tanh_sq_lt_one w
    rw [← hy] at this; nlinarith
  have g1 := mul_neg_geom_sum (x * x) (n + 1)
  have g2 := mul_neg_geom_sum (y * y) (n + 1)
  have g3 := mul_neg_geom_sum (x * y) (n + 1)
  set P := ∑ l ∈ range (n + 1), (x * x) ^ l
  set Q := ∑ l ∈ range (n + 1), (y * y) ^ l
  set D := ∑ l ∈ range (n + 1), (x * y) ^ l
  refine le_of_mul_le_mul_right ?_ (mul_pos hx1 hy1)
  calc P * Q * ((1 - x * x) * (1 - y * y)) = ((1 - x * x) * P) * ((1 - y * y) * Q) := by ring
    _ ≤ ((1 - x * y) * D) ^ 2 := by
      rw [g1, g2, g3, mul_pow, mul_pow, mul_pow]
      nlinarith [sq_nonneg (x ^ (n + 1) - y ^ (n + 1))]
    _ = (1 - x * y) ^ 2 * D ^ 2 := by ring
    _ = _ := by rw [hxy]; ring

/-- The bound near `1`. -/
theorem dot_exp (s t : ℝ) :
    (∑ j, pw n (Real.exp (-s)) j * pw n (Real.exp (-s)) j)
        * (∑ j, pw n (Real.exp (-t)) j * pw n (Real.exp (-t)) j)
      ≤ Real.cosh (n * (s - t)) * (∑ j, pw n (Real.exp (-s)) j * pw n (Real.exp (-t)) j) ^ 2 := by
  have e : ∀ (x : ℝ) (k : ℕ), Real.exp x ^ k = Real.exp (k * x) := fun x k => (Real.exp_natCast_mul k x).symm
  have h1 : ∀ i j : Fin (n + 1),
      pw n (Real.exp (-s)) i * pw n (Real.exp (-s)) i * (pw n (Real.exp (-t)) j * pw n (Real.exp (-t)) j)
        + pw n (Real.exp (-s)) j * pw n (Real.exp (-s)) j * (pw n (Real.exp (-t)) i * pw n (Real.exp (-t)) i)
      ≤ 2 * (Real.cosh (n * (s - t)) * (pw n (Real.exp (-s)) i * pw n (Real.exp (-t)) i
          * (pw n (Real.exp (-s)) j * pw n (Real.exp (-t)) j))) := by
    intro i j
    set θ : ℝ := (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * (s - t) with hθ
    have h2 : Real.cosh θ ≤ Real.cosh (n * (s - t)) := by
      rw [Real.cosh_le_cosh, hθ, abs_mul, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hi : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      have hj : ((j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    have h3 : pw n (Real.exp (-s)) i * pw n (Real.exp (-s)) i
          * (pw n (Real.exp (-t)) j * pw n (Real.exp (-t)) j)
        + pw n (Real.exp (-s)) j * pw n (Real.exp (-s)) j
          * (pw n (Real.exp (-t)) i * pw n (Real.exp (-t)) i)
        = 2 * (Real.cosh θ * (pw n (Real.exp (-s)) i * pw n (Real.exp (-t)) i
          * (pw n (Real.exp (-s)) j * pw n (Real.exp (-t)) j))) := by
      rw [Real.cosh_eq]
      simp only [pw, e, ← Real.exp_add]
      have h : ∀ A B C : ℝ, 2 * ((A + B) / 2 * C) = A * C + B * C := fun A B C => by ring
      rw [h, ← Real.exp_add, ← Real.exp_add, hθ]
      congr 2 <;> ring
    rw [h3]
    have h4 : 0 ≤ pw n (Real.exp (-s)) i * pw n (Real.exp (-t)) i
          * (pw n (Real.exp (-s)) j * pw n (Real.exp (-t)) j) := by unfold pw; positivity
    linarith [mul_le_mul_of_nonneg_right h2 h4]
  have h5 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (n + 1)))) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (n + 1)))) => h1 i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h5
  rw [sq]
  linarith

end Shepp.Gauss
