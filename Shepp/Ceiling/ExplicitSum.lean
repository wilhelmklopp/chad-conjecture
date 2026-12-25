import Shepp.Ceiling.Main

/-!
# The upper bound with a given error in each step

`expectedZeros_le_of_err`: if `Fd b ≤ Fc b + g m` for all generic `b` with `m + 1` entries, then
`E N_n ≤ 2 (1/2 + … + 1/(n+1)) + 4 + 2 R`, where `R` bounds the sums of `g m / (m + 1)`.
-/

open MeasureTheory Finset

namespace Shepp

variable {m N : ℕ}

/-- The mean number of passages, by adding the kicks one at a time, with an error `g m` in the
step from `m` to `m + 1` kicks. -/
theorem meanPass_le_of_err {g : ℕ → ℝ}
    (hg : ∀ (m : ℕ) (b : Fin (m + 1) → ℝ), 1 ≤ m → Generic b → Fd b ≤ Fc b + g m) (m : ℕ) :
    ∀ b : Fin (m + 1) → ℝ, Generic b →
      2 * meanPass b ≤ ∑ s ∈ range (m + 1), 1 / ((s : ℝ) + 1) - 1 + 2 * exceed b
        + ∑ s ∈ range m, g (s + 1) / ((s : ℝ) + 2) := by
  induction m with
  | zero =>
    intro b _
    rw [meanPass_one]
    have := exceed_nonneg b
    simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty]
    norm_num
    exact this
  | succ m ih =>
    intro b hb
    have hm : 1 ≤ m + 1 := by omega
    have h1 := meanPass_succ hm b hb
    have h2 := hg (m + 1) b hm hb
    have h3 := Fc_eq hm hb
    have h4 := key_inequality hm hb.1
    have h5 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 2)))) =>
      ih (others b i) (generic_others hb i)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      at h5
    push_cast at h1 h3 h5
    set P := meanPass b
    set Q := ∑ i, meanPass (others b i)
    set E := ∑ i, exceed (others b i)
    set H := ∑ s ∈ range (m + 1), 1 / ((s : ℝ) + 1) with hH
    set R := ∑ s ∈ range m, g (s + 1) / ((s : ℝ) + 2) with hR
    rw [sum_range_succ, ← hH, sum_range_succ _ m, ← hR]
    have hk2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hP : 2 * P * ((m : ℝ) + 1 + 1) = 2 * Q + Fd b := by
      rw [h1]; field_simp
    have hmain : 2 * P * ((m : ℝ) + 1 + 1)
        ≤ (H - 1 + 1 / ((m : ℝ) + 1 + 1) + 2 * exceed b + R
          + g (m + 1) / ((m : ℝ) + 1 + 1)) * ((m : ℝ) + 1 + 1) := by
      have e : (H - 1 + 1 / ((m : ℝ) + 1 + 1) + 2 * exceed b + R
          + g (m + 1) / ((m : ℝ) + 1 + 1)) * ((m : ℝ) + 1 + 1)
          = ((m : ℝ) + 1 + 1) * (H - 1) + 1 + 2 * (((m : ℝ) + 1 + 1) * exceed b)
            + ((m : ℝ) + 1 + 1) * R + g (m + 1) := by
        field_simp
      rw [e, hP]
      linarith
    have := le_of_mul_le_mul_right hmain hk2
    push_cast
    have e2 : (m : ℝ) + 2 = (m : ℝ) + 1 + 1 := by ring
    rw [e2]
    linarith

/-- The upper bound for the mean number of zeros when the sums of the errors are bounded. -/
theorem expectedZeros_le_of_err {g : ℕ → ℝ} {R : ℝ}
    (hg : ∀ (m : ℕ) (b : Fin (m + 1) → ℝ), 1 ≤ m → Generic b → Fd b ≤ Fc b + g m)
    (hR : ∀ m : ℕ, ∑ s ∈ range m, g (s + 1) / ((s : ℝ) + 2) ≤ R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0)
    (hsymm : μ.map (fun x => -x) = μ) (n : ℕ) :
    expectedZeros μ n ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) + (4 + 2 * R) := by
  have : NullSingletonClass μ := ⟨hatom⟩
  set H := ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1)
  have h := expectedZeros_le (n := n) μ hsymm (c := (H - 1 + 2 + R) / 2) fun b hb => by
    have h1 := meanPass_le_of_err hg n b hb
    have h2 := exceed_le_one b
    have h3 := hR n
    linarith
  linarith

/-- One step of the comparison of `∑ k ^ (-s) / (k + 1)` with an integral. -/
theorem rpow_div_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {k : ℝ} (hk : 1 ≤ k) :
    k ^ (-s) / (k + 1) ≤ (k ^ (-s) - (k + 1) ^ (-s)) / s := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k + 1 := by linarith
  have h := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / (k + 1)))
    (by rw [neg_le_neg_iff, div_le_one hk1]; linarith) hs0.le hs1
  have e : 1 + -(1 / (k + 1)) = k / (k + 1) := by field_simp; ring
  rw [e, Real.div_rpow hk0.le hk1.le] at h
  have hp : 0 < k ^ s := Real.rpow_pos_of_pos hk0 s
  have hp1 : 0 < (k + 1) ^ s := Real.rpow_pos_of_pos hk1 s
  rw [Real.rpow_neg hk0.le, Real.rpow_neg hk1.le, le_div_iff₀ hs0]
  have h2 : ((k + 1) ^ s)⁻¹ ≤ (k ^ s)⁻¹ * (1 + s * -(1 / (k + 1))) := by
    have := mul_le_mul_of_nonneg_left h (inv_pos.2 hp).le
    refine le_trans (le_of_eq ?_) this
    field_simp
  have e2 : (k ^ s)⁻¹ / (k + 1) * s = (k ^ s)⁻¹ - (k ^ s)⁻¹ * (1 + s * -(1 / (k + 1))) := by ring
  rw [e2]
  linarith

/-- `∑ k ^ (-s) / (k + 1) ≤ M ^ (-s) / s` for the sum over `k ≥ M`. -/
theorem sum_rpow_div_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ j ∈ range N, ((M + j : ℕ) : ℝ) ^ (-s) / (((M + j : ℕ) : ℝ) + 1)
      ≤ (M : ℝ) ^ (-s) / s := by
  have h : ∑ j ∈ range N, ((M + j : ℕ) : ℝ) ^ (-s) / (((M + j : ℕ) : ℝ) + 1)
      ≤ ((M : ℝ) ^ (-s) - ((M + N : ℕ) : ℝ) ^ (-s)) / s := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have hk : (1 : ℝ) ≤ ((M + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + N)
      have h1 := rpow_div_le hs0 hs1 hk
      have e : ((M + (N + 1) : ℕ) : ℝ) = ((M + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e]
      calc _ ≤ _ := add_le_add ih h1
        _ = _ := by ring
  refine h.trans (div_le_div_of_nonneg_right ?_ hs0.le)
  linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (M + N)) (-s)]

/-- `∑ 1 / √(k + 1) ≤ 2 √N`. -/
theorem sum_sqrt_div_le (N : ℕ) :
    ∑ s ∈ range N, √((s : ℝ) + 2) / ((s : ℝ) + 2) ≤ 2 * √((N : ℝ) + 1) - 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    set x := √((N : ℝ) + 1) with hx
    set y := √((N : ℝ) + 2) with hy
    have hx2 : x ^ 2 = N + 1 := Real.sq_sqrt (by linarith)
    have hy2 : y ^ 2 = N + 2 := Real.sq_sqrt (by linarith)
    have hx0 : 0 < x := Real.sqrt_pos.2 (by linarith)
    have hy0 : 0 < y := Real.sqrt_pos.2 (by linarith)
    have e : √(((N + 1 : ℕ) : ℝ) + 1) = y := by rw [hy]; congr 1; push_cast; ring
    rw [e]
    have hstep : y / ((N : ℝ) + 2) ≤ 2 * y - 2 * x := by
      rw [← hy2, div_le_iff₀ (by positivity)]
      have h1 : (y - x) * (y + x) = 1 := by nlinarith
      have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
      have h2 : 1 ≤ (y - x) * (2 * y) := by nlinarith
      nlinarith
    linarith

namespace Comparison

/-- The trivial bound, from Bessel's inequality. -/
theorem sub_le_sqrt {b : Fin (m + 1) → ℝ} (hb : Generic b) :
    Fd b - Fc b ≤ √((m : ℝ) + 1) := by
  classical
  have h1 : Fd b ≤ ∑ i, infl b i := by
    refine sum_le_sum fun i _ => ?_
    refine avgSign_mono fun e => ?_
    split_ifs
    · exact PD_le_one _
    · exact le_rfl
  have h2 : 0 ≤ Fc b := by
    refine sum_nonneg fun i _ => avgSign_nonneg fun e => ?_
    split_ifs
    · exact PC_nonneg _
    · norm_num
  have h3 : ∑ i, infl b i ≤ √((m : ℝ) + 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h4 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (m + 1)))) (f := infl b)
    rw [card_univ, Fintype.card_fin] at h4
    push_cast at h4
    have h5 := sum_infl_sq_le hb
    have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  linarith

theorem sum_infl_le {b : Fin (m + 1) → ℝ} (hb : Generic b) :
    ∑ i, infl b i ≤ √((m : ℝ) + 1) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h4 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (m + 1)))) (f := infl b)
  rw [card_univ, Fintype.card_fin] at h4
  push_cast at h4
  have h5 := sum_infl_sq_le hb
  have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- The influences against the magnitudes, over any set of indices. -/
theorem sum_mul_infl_le {b : Fin (m + 1) → ℝ} (hb : Generic b) (s : Finset (Fin (m + 1))) {D : ℝ}
    (hD : ∑ i ∈ s, b i ^ 2 ≤ D) : ∑ i ∈ s, b i * infl b i ≤ √D := by
  refine Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq s b (infl b)).trans ?_)
  have h1 : ∑ i ∈ s, infl b i ^ 2 ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun i => sq_nonneg _).trans (sum_infl_sq_le hb)
  have h2 : 0 ≤ ∑ i ∈ s, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h3 : 0 ≤ ∑ i ∈ s, infl b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  nlinarith

theorem infl_le_one (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : infl b i ≤ 1 := by
  rw [← avgSign_const (m := m) 1]
  refine avgSign_mono fun e => ?_
  split_ifs <;> norm_num

open Classical in
/-- The part of the index `i` in `Fd b - Fc b`. -/
noncomputable def part (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  avgSign fun e : Fin m → ℝ => if |lin (others b i) e| < b i then
    PD (fun j => others b i j * e j) - PC (fun j => others b i j * e j) else 0

theorem sub_eq_sum_part (b : Fin (m + 1) → ℝ) : Fd b - Fc b = ∑ i, part b i := by
  classical
  unfold Fd Fc part
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← avgSign_sub]
  refine avgSign_congr fun e => ?_
  split_ifs <;> simp

/-- A bound for the difference of the probabilities bounds the part of `i`. -/
theorem part_le (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (D : ℝ) (hD : ∀ e : Fin m → Bool,
      |lin (others b i) fun j => sg (e j)| < b i →
        PD (fun j => others b i j * sg (e j)) - PC (fun j => others b i j * sg (e j)) ≤ D) :
    part b i ≤ D * infl b i := by
  classical
  rw [part, infl, ← avgSign_mul_left]
  refine avgSign_mono fun e => ?_
  split_ifs with h
  · rw [mul_one]; exact hD e h
  · simp

end Comparison

end Shepp
