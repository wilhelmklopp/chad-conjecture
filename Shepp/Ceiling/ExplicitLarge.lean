import Shepp.Ceiling.ExplicitSum

/-! # A large magnitude: the error with explicit constants -/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

namespace Insertion

/-- The insertion bound for one entry `v i`, before any simplification. `L` is the number of dyadic
scales. -/
theorem insertion_gen (hn : 1 ≤ n) (v : Fin (n + 1) → ℝ) (hv : ∀ j, v j ≠ 0) (i : Fin (n + 1))
    {Δ : ℝ} (hΔ : 4 * ((1 + (∑ j, others v i j) ^ 2 / ∑ j, others v i j ^ 2) / n) ^ (1 / 3 : ℝ) ≤ Δ)
    (h2 : ∑ j, others v i j ^ 2 + (∑ j, others v i j) ^ 2 ≤ 2) :
    PD v ≤ PC v + |∑ j, v j| * Δ / |v i|
      + (|∑ j, v j| + |∑ j, others v i j| + 3 * ((Nat.log 2 n + 1 : ℕ) : ℝ))
        / (((n : ℝ) + 1) * |v i|) + 1 / ((n : ℝ) + 1) := by
  have hw0 : ∀ j, others v i j ≠ 0 := fun j => hv _
  have ha : 0 < |v i| := abs_pos.2 (hv i)
  obtain ⟨M, hM, hMavg⟩ := exists_max_bound (others v i) (Nat.log 2 n + 1)
    (Nat.lt_pow_succ_log_self (by norm_num) n)
  have hM0 : ∀ τ, 0 ≤ M τ := fun τ => (abs_nonneg _).trans (hM τ 0 (Nat.zero_le _))
  have hτ : ∀ τ : Equiv.Perm (Fin n),
      (∑ r : Fin (n + 1), if |lin v (wt (ins i r τ))| < |∑ j, v j| then (1 : ℝ) else 0)
          / ((n : ℝ) + 1)
        ≤ unif.real {U | |v i * U + lin (others v i) (wt τ)| < |∑ j, v j|}
          + (|∑ j, v j| + (|∑ j, others v i j| + 2 * M τ)) / (((n : ℝ) + 1) * |v i|)
          + 1 / ((n : ℝ) + 1) := by
    intro τ
    refine tau_abs n (hv i) (lin (others v i) (wt τ)) |∑ j, v j| (|∑ j, others v i j| + 2 * M τ)
      (abs_nonneg _) (by linarith [hM0 τ, abs_nonneg (∑ j, others v i j)])
      (fun r => lin v (wt (ins i r τ)))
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
      _ ≤ |∑ j, others v i j| + 2 * M τ := by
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
            + ((|∑ j, v j| + |∑ j, others v i j|) / (((n : ℝ) + 1) * |v i|)
              + 1 / ((n : ℝ) + 1)))) :=
    avgPerm_mono fun τ => (hτ τ).trans (le_of_eq (by ring))
  rw [avgPerm_add, avgPerm_add, avgPerm_const_mul, avgPerm_const] at hmono
  have hΨ := avg_psi_le hn v hv i Δ (fun z _ => by
    have h := interval_le hn (others v i) hw0 (z - |v i|) (z + |v i|)
    refine le_trans (le_trans (le_of_eq ?_) h) (add_le_add le_rfl hΔ)
    exact congrArg avgPerm (funext fun τ => by split_ifs <;> rfl))
  have hA : avgPerm M ≤ 3 / 2 * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have h3 : (∑ x, others v i x ^ 2 + (∑ x, others v i x) ^ 2 + 1) / 2 ≤ 3 / 2 := by linarith
    have h4 : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hc : 0 ≤ 2 / (((n : ℝ) + 1) * |v i|) := by positivity
  have hA2 := mul_le_mul_of_nonneg_left hA hc
  have e : (|∑ j, v j| + |∑ j, others v i j| + 3 * ((Nat.log 2 n + 1 : ℕ) : ℝ))
        / (((n : ℝ) + 1) * |v i|)
      = (|∑ j, v j| + |∑ j, others v i j|) / (((n : ℝ) + 1) * |v i|)
        + 2 / (((n : ℝ) + 1) * |v i|) * (3 / 2 * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by ring
  rw [hPD, e]
  linarith

end Insertion

namespace Comparison

open Insertion

/-- The part of the index `i`, by inserting the larger magnitude `b p` last. -/
theorem part_le_insertion (hn : 1 ≤ n) {b : Fin (n + 1 + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) {i p : Fin (n + 1 + 1)} (hip : p ≠ i) (hle : b i ≤ b p) {K Δ : ℝ}
    (hK : (b p + b i) ^ 2 ≤ K * (1 - b p ^ 2 - b i ^ 2)) (hΔ0 : 0 ≤ Δ)
    (hΔ : 4 * ((1 + K) / n) ^ (1 / 3 : ℝ) ≤ Δ) :
    part b i ≤ (b i * (Δ / b p) + (3 * ((Nat.log 2 n + 1 : ℕ) : ℝ) / (((n : ℝ) + 1) * b p)
      + 4 / ((n : ℝ) + 1))) * infl b i := by
  refine part_le b i _ fun e he => ?_
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hip
  set v : Fin (n + 1) → ℝ := fun j => others b i j * sg (e j) with hv
  have hvne : ∀ j, v j ≠ 0 := fun j => mul_ne_zero (hb.1 _).ne' (sg_ne_zero _)
  have hT : |∑ j, v j| < b i := he
  have hvj : |v j| = b p := by
    rw [hv]
    simp only [others]
    rw [abs_mul, abs_sg, mul_one, hj, abs_of_pos (hb.1 p)]
  have hbp := hb.1 p
  have hbi := hb.1 i
  have hsq : ∑ l, v l ^ 2 = 1 - b i ^ 2 := by
    have : ∀ l, v l ^ 2 = b (i.succAbove l) ^ 2 := fun l => by
      rw [hv]
      simp only [others]
      rw [mul_pow, pow_two (sg _), sg_sq, mul_one]
    simp only [this]
    rw [← hnorm, Fin.sum_univ_succAbove _ i]; ring
  have hsq0 : ∑ l, others v j l ^ 2 = 1 - b p ^ 2 - b i ^ 2 := by
    have h1 : ∑ l, v l ^ 2 = v j ^ 2 + ∑ l, others v j l ^ 2 :=
      Fin.sum_univ_succAbove (fun l => v l ^ 2) j
    have h2 : v j ^ 2 = b p ^ 2 := by rw [← sq_abs, hvj]
    linarith
  have hpos : 0 < ∑ l, others v j l ^ 2 :=
    sum_pos (fun l _ => by have : others v j l ≠ 0 := hvne _; positivity) ⟨⟨0, hn⟩, mem_univ _⟩
  have hsum : ∑ l, v l = v j + ∑ l, others v j l := Fin.sum_univ_succAbove v j
  have hT0 : |∑ l, others v j l| ≤ b p + b i := by
    have h1 : ∑ l, others v j l = ∑ l, v l - v j := by linarith
    rw [h1]
    refine (abs_sub_le' _ _).trans ?_
    rw [hvj]; linarith
  have hT0sq : (∑ l, others v j l) ^ 2 ≤ (b p + b i) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT0 2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ' : 4 * ((1 + (∑ l, others v j l) ^ 2 / ∑ l, others v j l ^ 2) / n) ^ (1 / 3 : ℝ) ≤ Δ := by
    refine le_trans ?_ hΔ
    have h1 : (∑ l, others v j l) ^ 2 / ∑ l, others v j l ^ 2 ≤ K := by
      rw [div_le_iff₀ hpos, hsq0]
      exact hT0sq.trans hK
    gcongr
  have h := insertion_gen hn v hvne j hΔ' (by
    rw [hsq0]
    nlinarith [sq_nonneg (b p - b i), sq_nonneg (b p), sq_nonneg (b i), hsq0, hpos])
  rw [hvj] at h
  have h1 : |∑ l, v l| * Δ / b p ≤ b i * (Δ / b p) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hT.le (by positivity)
  have hL0 : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (|∑ l, v l| + |∑ l, others v j l| + 3 * ((Nat.log 2 n + 1 : ℕ) : ℝ))
        / (((n : ℝ) + 1) * b p)
      ≤ 3 * ((Nat.log 2 n + 1 : ℕ) : ℝ) / (((n : ℝ) + 1) * b p) + 3 / ((n : ℝ) + 1) := by
    have e1 : 3 / ((n : ℝ) + 1) = 3 * b p / (((n : ℝ) + 1) * b p) := by field_simp
    rw [e1, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  have e2 : 4 / ((n : ℝ) + 1) = 3 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
  rw [e2]
  linarith

/-- Sum over a set of indices of bounds of the form `(b i * X + Y) * infl b i`. -/
theorem sum_part_le {b : Fin (m + 1) → ℝ} (hb : Generic b) (s : Finset (Fin (m + 1))) {X Y D : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hD : ∑ i ∈ s, b i ^ 2 ≤ D)
    (h : ∀ i ∈ s, part b i ≤ (b i * X + Y) * infl b i) :
    ∑ i ∈ s, part b i ≤ X * √D + Y * √((m : ℝ) + 1) := by
  refine (sum_le_sum h).trans ?_
  have e : ∑ i ∈ s, (b i * X + Y) * infl b i
      = X * ∑ i ∈ s, b i * infl b i + Y * ∑ i ∈ s, infl b i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_mul_infl_le hb s hD) hX)
    (mul_le_mul_of_nonneg_left ?_ hY)
  exact (sum_le_univ_sum_of_nonneg fun i => infl_nonneg b i).trans (sum_infl_le hb)

/-- The direct bound for one index. -/
theorem part_le_direct (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1)) :
    part b i ≤ 8 * (m : ℝ) ^ (-(1 / 4) : ℝ) := by
  have h0 : 0 ≤ 8 * (m : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
  refine (part_le b i _ fun e _ => ?_).trans (mul_le_of_le_one_right h0 (infl_le_one b i))
  have := PD_le hm (fun j => others b i j * sg (e j))
    fun j => mul_ne_zero (hb.1 _).ne' (sg_ne_zero _)
  linarith

end Comparison

end Shepp
