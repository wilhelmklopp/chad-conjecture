import Shepp.Ceiling.ExplicitS
import Shepp.Exponents.Normal

/-!
# Small sharp facts

The mean of `|ε₁ + … + ε_k|`, the sum of the influences, `exceed ≤ 1/4`, the density at `0`, and the
first absolute moment, with errors of second order in the largest magnitude.
-/

open MeasureTheory Finset

namespace Shepp

variable {n m k N : ℕ}

namespace Sharp

open Comparison

/-! ### The mean of `|ε₁ + … + ε_k|` -/

/-- The mean of the absolute value of a sum of `n` fair signs. -/
noncomputable def walk (n : ℕ) : ℝ := avgSign fun e : Fin n → ℝ => |∑ j, e j|

open Classical in
theorem prob_walk (n : ℕ) : ∀ j : ℕ,
    avgSign (fun e : Fin n → ℝ => if ∑ i, e i = 2 * (j : ℝ) - n then (1 : ℝ) else 0)
      = (n.choose j : ℝ) / 2 ^ n := by
  induction n with
  | zero =>
    intro j
    rcases j with _ | j
    · simp [avgSign]
    · have : ¬ (0 : ℝ) = 2 * ((j : ℝ) + 1) := by positivity
      simp [avgSign, this]
  | succ n ih =>
    intro j
    rw [avgSign_succ _ 0]
    simp only [Fin.sum_univ_succAbove _ (0 : Fin (n + 1)), Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    have hsplit : avgSign (fun e : Fin n → ℝ =>
        ((if 1 + ∑ i, e i = 2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ) then (1 : ℝ) else 0)
          + if -1 + ∑ i, e i = 2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) / 2)
        = 1 / 2 * avgSign (fun e : Fin n → ℝ =>
            if 1 + ∑ i, e i = 2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ) then (1 : ℝ) else 0)
          + 1 / 2 * avgSign (fun e : Fin n → ℝ =>
            if -1 + ∑ i, e i = 2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) := by
      rw [← avgSign_mul_left, ← avgSign_mul_left, ← avgSign_add]
      exact congrArg avgSign (funext fun e => by ring)
    rw [hsplit]
    have h2 : (fun e : Fin n → ℝ =>
        if -1 + ∑ i, e i = 2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ) then (1 : ℝ) else 0)
        = fun e => if ∑ i, e i = 2 * (j : ℝ) - n then (1 : ℝ) else 0 := by
      funext e
      have : -1 + ∑ i, e i = 2 * (j : ℝ) - ((n + 1 : ℕ) : ℝ) ↔ ∑ i, e i = 2 * (j : ℝ) - n := by
        push_cast; constructor <;> intro h <;> linarith
      simp only [this]
    rw [h2, ih j]
    rcases j with _ | j
    · have h1 : avgSign (fun e : Fin n → ℝ =>
          if 1 + ∑ i, e i = 2 * ((0 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) = 0 := by
        refine (avgSign_congr (G := fun _ => 0) fun e => ?_).trans (avgSign_const 0)
        refine ite_eq_right fun h => ?_
        have h3 : -(n : ℝ) ≤ ∑ i, sg (e i) := by
          have : ∑ _i : Fin n, (-1 : ℝ) ≤ ∑ i, sg (e i) := sum_le_sum fun i _ => by
            unfold sg; split_ifs <;> norm_num
          simpa using this
        push_cast at h
        linarith
      rw [h1]
      simp only [Nat.choose_zero_right, Nat.cast_one]
      rw [pow_succ]; field_simp; norm_num
    · have h1 : (fun e : Fin n → ℝ =>
          if 1 + ∑ i, e i = 2 * ((j + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) then (1 : ℝ) else 0)
          = fun e => if ∑ i, e i = 2 * (j : ℝ) - n then (1 : ℝ) else 0 := by
        funext e
        have : 1 + ∑ i, e i = 2 * ((j + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)
            ↔ ∑ i, e i = 2 * (j : ℝ) - n := by
          push_cast; constructor <;> intro h <;> linarith
        simp only [this]
      rw [h1, ih j, Nat.choose_succ_succ, pow_succ]
      push_cast
      field_simp

/-- A sum of signs is an integer of the parity of their number. -/
theorem exists_int_walk (e : Fin n → Bool) : ∃ z : ℤ, ∑ i, sg (e i) = z ∧ (z - n) % 2 = 0 := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨z, h1, h2⟩ := ih fun i => e i.succ
    rw [Fin.sum_univ_succ, h1]
    cases e 0
    · exact ⟨-1 + z, by simp [sg], by push_cast; omega⟩
    · exact ⟨1 + z, by simp [sg], by push_cast; omega⟩

open Classical in
theorem walk_succ (n : ℕ) :
    walk (n + 1) = walk n + avgSign (fun e : Fin n → ℝ => if ∑ i, e i = 0 then (1 : ℝ) else 0) := by
  unfold walk
  rw [avgSign_succ _ 0, ← avgSign_add]
  refine avgSign_congr fun e => ?_
  simp only [Fin.sum_univ_succAbove _ (0 : Fin (n + 1)), Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  obtain ⟨z, hz, -⟩ := exists_int_walk e
  rw [hz]
  rcases lt_trichotomy z 0 with h | h | h
  · have h1 : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    rw [ite_eq_right (by linarith), abs_of_nonpos (by linarith), abs_of_neg (by linarith),
      abs_of_neg (by linarith)]
    ring
  · subst h; simp
  · have h1 : (1 : ℝ) ≤ z := by exact_mod_cast h
    rw [ite_eq_right (by linarith), abs_of_pos (by linarith), abs_of_nonneg (by linarith),
      abs_of_pos (by linarith)]
    ring

theorem walk_even_succ (j : ℕ) : walk (2 * j + 1) = walk (2 * j) + (j.centralBinom : ℝ) / 4 ^ j := by
  classical
  rw [walk_succ]
  have h := prob_walk (2 * j) j
  have e : (2 * (j : ℝ) - ((2 * j : ℕ) : ℝ)) = 0 := by push_cast; ring
  rw [e, pow_mul] at h
  norm_num at h
  rw [h]
  rfl

theorem walk_odd_succ (j : ℕ) : walk (2 * j + 1 + 1) = walk (2 * j + 1) := by
  classical
  rw [walk_succ]
  have : avgSign (fun e : Fin (2 * j + 1) → ℝ => if ∑ i, e i = 0 then (1 : ℝ) else 0) = 0 := by
    refine (avgSign_congr (G := fun _ => 0) fun e => ite_eq_right fun h => ?_).trans
      (avgSign_const 0)
    obtain ⟨z, hz, h2⟩ := exists_int_walk e
    rw [hz] at h
    have : z = 0 := by exact_mod_cast h
    subst this
    push_cast at h2
    omega
  rw [this, add_zero]

theorem walk_odd (j : ℕ) : walk (2 * j + 1) = (2 * j + 1) * (j.centralBinom : ℝ) / 4 ^ j := by
  induction j with
  | zero =>
    rw [walk_even_succ]
    simp [walk, avgSign]
  | succ j ih =>
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [walk_even_succ, e, walk_odd_succ, ih]
    have h : ((j : ℝ) + 1) * ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * (j.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    have h4 : (0 : ℝ) < 4 ^ j := by positivity
    rw [pow_succ]
    push_cast
    field_simp
    linarith

theorem walk_mono_step (j : ℕ) (hj : 32 ≤ j) : walk (2 * j + 1) ^ 2 ≤ (81 / 100) ^ 2 * (2 * j) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [walk_odd]
    have : (Nat.centralBinom 32 : ℝ) = 1832624140942590534 := by
      have : Nat.centralBinom 32 = 1832624140942590534 := by decide +kernel
      exact_mod_cast this
    rw [this]; norm_num
  | succ j hj ih =>
    have hjR : (32 : ℝ) ≤ j := by exact_mod_cast hj
    have h : ((j : ℝ) + 1) * ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * (j.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    have h1 : walk (2 * (j + 1) + 1) = (2 * j + 3) / (2 * j + 2) * walk (2 * j + 1) := by
      rw [walk_odd, walk_odd, pow_succ]
      have h4 : (0 : ℝ) < 4 ^ j := by positivity
      push_cast
      field_simp
      linear_combination (2 * (2 * (j : ℝ) + 3)) * h
    rw [h1, mul_pow, div_pow]
    calc (2 * (j : ℝ) + 3) ^ 2 / (2 * j + 2) ^ 2 * walk (2 * j + 1) ^ 2
        ≤ (2 * (j : ℝ) + 3) ^ 2 / (2 * j + 2) ^ 2 * ((81 / 100) ^ 2 * (2 * j)) := by gcongr
      _ ≤ (81 / 100) ^ 2 * (2 * ((j + 1 : ℕ) : ℝ)) := by
        push_cast
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

theorem walk_nonneg (n : ℕ) : 0 ≤ walk n := by
  unfold walk
  exact avgSign_nonneg fun e => abs_nonneg _

/-- `E |ε₁ + … + ε_{m+1}| ≤ 0.81 √m` for `m ≥ 64`. -/
theorem walk_le (hm : 64 ≤ m) : walk (m + 1) ≤ 81 / 100 * √(m : ℝ) := by
  have key : ∀ j : ℕ, 32 ≤ j → walk (2 * j + 1) ≤ 81 / 100 * √(((2 * j : ℕ)) : ℝ) := by
    intro j hj
    refine (pow_le_pow_iff_left₀ (walk_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have := walk_mono_step j hj
    exact_mod_cast this
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · exact key j (by omega)
  · rw [walk_odd_succ]
    refine (key j (by omega)).trans ?_
    gcongr
    push_cast; linarith

theorem sum_infl_le_walk {b : Fin (m + 1) → ℝ} (hb : Generic b) : ∑ i, infl b i ≤ walk (m + 1) := by
  simp only [infl_eq hb]
  rw [← avgSign_sum]
  refine avgSign_mono fun e => ?_
  rw [← sum_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rcases Real.sign_apply_eq (lin b fun j => sg (e j)) with h | h | h <;> rw [h] <;> norm_num

theorem sum_infl_le_sharp (hm : 64 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) :
    ∑ i, infl b i ≤ 81 / 100 * √(m : ℝ) := (sum_infl_le_walk hb).trans (walk_le hm)

/-! ### Passages after time one -/

theorem exceed_le_quarter {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) : exceed b ≤ 1 / 4 := by
  have h0 : 0 < dens b 0 := by
    have h := Key.mean_dens hb
    by_contra hc
    have hz : dens b 0 = 0 := le_antisymm (not_lt.1 hc) (dens_nonneg hb 0)
    have h1 := prob_eq_integral_dens hb MeasurableSet.univ
    have : ∀ x, dens b x = 0 := fun x =>
      le_antisymm ((SmallEntries.dens_le_zero hb x).trans hz.le) (dens_nonneg hb x)
    simp [this] at h1
  refine le_of_mul_le_mul_right ?_ h0
  unfold exceed
  have h1 : avgSign (fun e : Fin (m + 2) → ℝ => (cube (m + 2)).real {u | |lin b e| < lin b u})
      * dens b 0 ≤ avgSign fun e : Fin (m + 2) → ℝ => 1 / 2 * dens b (lin b e) := by
    rw [mul_comm, ← avgSign_mul_left]
    refine avgSign_mono fun e => ?_
    have h2 := tail_mul_le hb (abs_nonneg (lin b fun j => sg (e j)))
    rw [Key.dens_abs hb] at h2
    linarith
  rw [avgSign_mul_left, Key.mean_dens hb] at h1
  linarith

/-! ### The density at `0` -/

theorem gauss_zero_bounds : 69098 / 100000 ≤ gauss 0 ∧ gauss 0 ≤ 69099 / 100000 := by
  have e : gauss 0 = √(3 / (2 * Real.pi)) := by simp [gauss]
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  rw [e]
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem dens_scale {b : Fin (m + 1) → ℝ} {c : ℝ} (hc : 0 < c) (x : ℝ) :
    c * dens (fun j => c * b j) (c * x) = dens b x := by
  unfold dens
  have h : {u : Fin m → ℝ | |c * x - lin (others (fun j => c * b j) 0) u| ≤ c * b 0}
      = {u | |x - lin (others b 0) u| ≤ b 0} := by
    ext u
    have e : c * x - lin (others (fun j => c * b j) 0) u = c * (x - lin (others b 0) u) := by
      have : lin (others (fun j => c * b j) 0) u = c * lin (others b 0) u := lin_smul c (others b 0) u
      rw [this]; ring
    simp only [Set.mem_ofPred_eq, e, abs_mul, abs_of_pos hc, mul_le_mul_iff_right₀ hc]
  rw [h]
  by_cases h0 : b 0 = 0
  · simp [h0]
  · field_simp

/-- The density at `0` when the square sum is `s ^ 2`. -/
theorem dens_zero_near {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) {s r : ℝ} (hs : 0 < s)
    (hsum : ∑ j, b j ^ 2 = s ^ 2) (hr : ∀ j, b j ≤ r) (hrs : r ≤ 45 / 100 * s) :
    |s * dens b 0 - gauss 0| ≤ 14 / 100 * (r / s) ^ 2 := by
  have hc : 0 < s⁻¹ := inv_pos.2 hs
  have h1 := dens_sub_normal (c := fun j => s⁻¹ * b j) (fun j => mul_pos hc (hb j))
    (by simp only [mul_pow]; rw [← mul_sum, hsum]; field_simp) (β := r / s)
    (fun j => by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (hr j) hc.le)
    (by rw [div_le_iff₀ hs]; norm_num; linarith) 0
  have h2 := dens_scale (b := b) hc 0
  rw [mul_zero] at h2
  have h3 : dens (fun j => s⁻¹ * b j) 0 = s * dens b 0 := by
    rw [← h2]; field_simp
  rw [h3] at h1
  norm_num at h1 ⊢
  exact h1

/-- The probability in the continuous model is at least linear in the sum of the entries. -/
theorem lower_bound_sharp {b : Fin (m + 2) → ℝ} (hb : ∀ j, 0 < b j) (i : Fin (m + 2))
    (v : Fin (m + 1) → ℝ) (hv : ∀ j, |v j| = others b i j) (hT : |∑ j, v j| ≤ b i) :
    2 * dens b 0 * |∑ j, v j| ≤ PC v := by
  have hc : ∀ j, 0 < others b i j := fun j => hb _
  have h0 := abs_nonneg (∑ j, v j)
  set h := |∑ j, v j| with hh
  unfold PC
  rw [SmallEntries.real_abs_lin]
  have ev : (fun j => |v j|) = others b i := funext hv
  rw [ev]
  have h1 := (Key.su_dens hc).conc h0 hT
  rw [← Key.prob_abs hc, ← Key.prob_abs hc] at h1
  have h2 := dens_eq (by omega) hb i 0
  have h3 : {u : Fin (m + 1) → ℝ | |0 - lin (others b i) u| ≤ b i}
      = {u | |lin (others b i) u| ≤ b i} := by
    ext u; simp
  rw [h3] at h2
  have h4 : (cube (m + 1)).real {u | |lin (others b i) u| ≤ h}
      ≤ (cube (m + 1)).real {u | |lin (others b i) u| < h} := by
    have hsub : {u : Fin (m + 1) → ℝ | |lin (others b i) u| ≤ h}
        ⊆ {u | |lin (others b i) u| < h} ∪ {u | lin (others b i) u ∈ ({h} : Set ℝ)}
          ∪ {u | lin (others b i) u ∈ ({-h} : Set ℝ)} := by
      intro u hu
      have hu' : |lin (others b i) u| ≤ h := hu
      rcases hu'.lt_or_eq with h5 | h5
      · exact Or.inl (Or.inl h5)
      · rcases eq_or_eq_neg_of_abs_eq h5 with h6 | h6
        · exact Or.inl (Or.inr h6)
        · exact Or.inr h6
    have n : ∀ x : ℝ, (cube (m + 1)).real {u | lin (others b i) u ∈ ({x} : Set ℝ)} = 0 := fun x => by
      rw [prob_eq_integral_dens hc (measurableSet_singleton x),
        Measure.restrict_eq_zero.2 (measure_singleton x), integral_zero_measure]
    have c1 := (measureReal_mono (μ := cube (m + 1)) hsub).trans (measureReal_union_le _ _)
    have c2 := measureReal_union_le (μ := cube (m + 1)) {u | |lin (others b i) u| < h}
      {u | lin (others b i) u ∈ ({h} : Set ℝ)}
    linarith [n h, n (-h)]
  refine le_trans ?_ h4
  have hbi := hb i
  rw [h2]
  have e : 2 * ((cube (m + 1)).real {u | |lin (others b i) u| ≤ b i} / (2 * b i)) * h
      = h * (cube (m + 1)).real {u | |lin (others b i) u| ≤ b i} / b i := by field_simp
  rw [e, div_le_iff₀ hbi]
  linarith

/-- The first absolute moment, with an error of second order. -/
theorem abs_moment_le {b : Fin (m + 1 + 1) → ℝ} (hb : ∀ j, 0 < b j) {S r s : ℝ}
    (hS : ∑ j, b j ^ 2 = S) (hr : ∀ j, b j ≤ r) (hs : 0 < s) (hsS : s ^ 2 ≤ S - r ^ 2)
    (hrs : r ≤ 45 / 100 * s) :
    3 * ∫ u, |lin b u| ∂(cube (m + 1 + 1))
      ≤ 2 * S * ((gauss 0 + 14 / 100 * (r / s) ^ 2) / s) := by
  have h1 : ∀ u, |lin b u| = ∑ j, b j * (u j * SmallEntries.st (lin b u)) := by
    intro u
    rw [← SmallEntries.st_mul_self (lin b u)]
    conv_lhs => rw [mul_comm, lin, sum_mul]
    exact sum_congr rfl fun j _ => by rw [mul_assoc]; rfl
  simp only [h1]
  have hg0 : 0 ≤ gauss 0 := by have := gauss_zero_bounds.1; linarith
  have hr0 : 0 < r := (hb 0).trans_le (hr 0)
  rw [integral_finsetSum _ fun j _ => (SmallEntries.integrable_coord b j).const_mul _, ← hS, mul_sum,
    mul_sum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  have hj := hb j
  have h2 := SmallEntries.integral_coord_lin_le hb j
  have hoth : ∑ l, others b j l ^ 2 = S - b j ^ 2 := by
    rw [← hS, Fin.sum_univ_succAbove _ j, add_sub_cancel_left]; rfl
  have hbj : b j ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hj.le (hr j) 2
  have hpos : 0 < S - b j ^ 2 := by nlinarith
  set t := √(S - b j ^ 2) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hpos
  have ht2 : t ^ 2 = S - b j ^ 2 := Real.sq_sqrt hpos.le
  have hst : s ≤ t := Real.le_sqrt_of_sq_le (by linarith)
  have h3 := dens_zero_near (b := others b j) (fun l => hb _) ht0 (by rw [hoth, ht2])
    (fun l => hr _) (by linarith)
  have h4 : dens (others b j) 0 ≤ (gauss 0 + 14 / 100 * (r / s) ^ 2) / s := by
    have h5 : dens (others b j) 0 ≤ (gauss 0 + 14 / 100 * (r / t) ^ 2) / t := by
      rw [le_div_iff₀ ht0]
      have := (abs_le.1 h3).2
      linarith
    refine h5.trans ?_
    gcongr
  calc 3 * (b j * ∫ u, u j * SmallEntries.st (lin b u) ∂(cube (m + 1 + 1)))
      ≤ 3 * (b j * (2 / 3 * b j * dens (others b j) 0)) := by gcongr
    _ ≤ 3 * (b j * (2 / 3 * b j * ((gauss 0 + 14 / 100 * (r / s) ^ 2) / s))) := by gcongr
    _ = _ := by ring

end Sharp

end Shepp
