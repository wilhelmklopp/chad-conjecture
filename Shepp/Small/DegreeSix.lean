import Shepp.Small.CertificateSeven

/-!
# The exact bound in degree six

Let `δ` be the mean of `1 - Fd` over the choices of three out of `k` magnitudes `b 0 < b 1 < …`. Because
`Fd ≤ 1 - (1/2) [b 1 < 2 b 0] - (1/2) [b 2 < 2 b 0]` for three magnitudes (`Fd_three_le`), it is at least
`E k b / (2 * C(k, 3))`, where `E k b` is the sum of `k - 2 - i` over all pairs `i < j` with `b j < 2 b i`.
The certificates give `Fd b ≤ 1 + E6 b / 80` for six and `Fd b ≤ 1 + E7 b / 40` for seven magnitudes, that is,
`1 + δ / 2` and `1 + (7/4) δ`. In the sum over the numbers of magnitudes these two excesses are paid by the
term for three: `-1/3 + (1/2)/6 + (7/4)/7 = 0`.
-/

open MeasureTheory Finset

namespace Shepp

namespace Small.Fast

/-! ### Close pairs -/

open Classical in
/-- `1` if `v < 2 u`. -/
noncomputable def I (u v : ℝ) : ℝ := if v < 2 * u then 1 else 0

noncomputable def E3 (b : Fin 3 → ℝ) : ℝ :=
  (I (b 0) (b 1) + I (b 0) (b 2))

noncomputable def E4 (b : Fin 4 → ℝ) : ℝ :=
  2 * (I (b 0) (b 1) + I (b 0) (b 2) + I (b 0) (b 3))
    + (I (b 1) (b 2) + I (b 1) (b 3))

noncomputable def E5 (b : Fin 5 → ℝ) : ℝ :=
  3 * (I (b 0) (b 1) + I (b 0) (b 2) + I (b 0) (b 3) + I (b 0) (b 4))
    + 2 * (I (b 1) (b 2) + I (b 1) (b 3) + I (b 1) (b 4))
    + (I (b 2) (b 3) + I (b 2) (b 4))

noncomputable def E6 (b : Fin 6 → ℝ) : ℝ :=
  4 * (I (b 0) (b 1) + I (b 0) (b 2) + I (b 0) (b 3) + I (b 0) (b 4) + I (b 0) (b 5))
    + 3 * (I (b 1) (b 2) + I (b 1) (b 3) + I (b 1) (b 4) + I (b 1) (b 5))
    + 2 * (I (b 2) (b 3) + I (b 2) (b 4) + I (b 2) (b 5))
    + (I (b 3) (b 4) + I (b 3) (b 5))

noncomputable def E7 (b : Fin 7 → ℝ) : ℝ :=
  5 * (I (b 0) (b 1) + I (b 0) (b 2) + I (b 0) (b 3) + I (b 0) (b 4) + I (b 0) (b 5) + I (b 0) (b 6))
    + 4 * (I (b 1) (b 2) + I (b 1) (b 3) + I (b 1) (b 4) + I (b 1) (b 5) + I (b 1) (b 6))
    + 3 * (I (b 2) (b 3) + I (b 2) (b 4) + I (b 2) (b 5) + I (b 2) (b 6))
    + 2 * (I (b 3) (b 4) + I (b 3) (b 5) + I (b 3) (b 6))
    + (I (b 4) (b 5) + I (b 4) (b 6))

theorem sum_E3 (b : Fin 4 → ℝ) : ∑ i, E3 (others b i) = E4 b := by
  refine (Fin.sum_univ_four fun i : Fin 4 => E3 (others b i)).trans ?_
  simp only [E3, E4, show others b 0 0 = b 1 from rfl, show others b 0 1 = b 2 from rfl,
    show others b 0 2 = b 3 from rfl, show others b 1 0 = b 0 from rfl,
    show others b 1 1 = b 2 from rfl, show others b 1 2 = b 3 from rfl,
    show others b 2 0 = b 0 from rfl, show others b 2 1 = b 1 from rfl,
    show others b 2 2 = b 3 from rfl, show others b 3 0 = b 0 from rfl,
    show others b 3 1 = b 1 from rfl, show others b 3 2 = b 2 from rfl]
  ring

theorem sum_E4 (b : Fin 5 → ℝ) : ∑ i, E4 (others b i) = 2 * E5 b := by
  refine (Fin.sum_univ_five fun i : Fin 5 => E4 (others b i)).trans ?_
  simp only [E4, E5, show others b 0 0 = b 1 from rfl, show others b 0 1 = b 2 from rfl,
    show others b 0 2 = b 3 from rfl, show others b 0 3 = b 4 from rfl,
    show others b 1 0 = b 0 from rfl, show others b 1 1 = b 2 from rfl,
    show others b 1 2 = b 3 from rfl, show others b 1 3 = b 4 from rfl,
    show others b 2 0 = b 0 from rfl, show others b 2 1 = b 1 from rfl,
    show others b 2 2 = b 3 from rfl, show others b 2 3 = b 4 from rfl,
    show others b 3 0 = b 0 from rfl, show others b 3 1 = b 1 from rfl,
    show others b 3 2 = b 2 from rfl, show others b 3 3 = b 4 from rfl,
    show others b 4 0 = b 0 from rfl, show others b 4 1 = b 1 from rfl,
    show others b 4 2 = b 2 from rfl, show others b 4 3 = b 3 from rfl]
  ring

theorem sum_E5 (b : Fin 6 → ℝ) : ∑ i, E5 (others b i) = 3 * E6 b := by
  refine (Fin.sum_univ_six fun i : Fin 6 => E5 (others b i)).trans ?_
  simp only [E5, E6, show others b 0 0 = b 1 from rfl, show others b 0 1 = b 2 from rfl,
    show others b 0 2 = b 3 from rfl, show others b 0 3 = b 4 from rfl,
    show others b 0 4 = b 5 from rfl, show others b 1 0 = b 0 from rfl,
    show others b 1 1 = b 2 from rfl, show others b 1 2 = b 3 from rfl,
    show others b 1 3 = b 4 from rfl, show others b 1 4 = b 5 from rfl,
    show others b 2 0 = b 0 from rfl, show others b 2 1 = b 1 from rfl,
    show others b 2 2 = b 3 from rfl, show others b 2 3 = b 4 from rfl,
    show others b 2 4 = b 5 from rfl, show others b 3 0 = b 0 from rfl,
    show others b 3 1 = b 1 from rfl, show others b 3 2 = b 2 from rfl,
    show others b 3 3 = b 4 from rfl, show others b 3 4 = b 5 from rfl,
    show others b 4 0 = b 0 from rfl, show others b 4 1 = b 1 from rfl,
    show others b 4 2 = b 2 from rfl, show others b 4 3 = b 3 from rfl,
    show others b 4 4 = b 5 from rfl, show others b 5 0 = b 0 from rfl,
    show others b 5 1 = b 1 from rfl, show others b 5 2 = b 2 from rfl,
    show others b 5 3 = b 3 from rfl, show others b 5 4 = b 4 from rfl]
  ring

theorem sum_E6 (b : Fin 7 → ℝ) : ∑ i, E6 (others b i) = 4 * E7 b := by
  refine (Fin.sum_univ_seven fun i : Fin 7 => E6 (others b i)).trans ?_
  simp only [E6, E7, show others b 0 0 = b 1 from rfl, show others b 0 1 = b 2 from rfl,
    show others b 0 2 = b 3 from rfl, show others b 0 3 = b 4 from rfl,
    show others b 0 4 = b 5 from rfl, show others b 0 5 = b 6 from rfl,
    show others b 1 0 = b 0 from rfl, show others b 1 1 = b 2 from rfl,
    show others b 1 2 = b 3 from rfl, show others b 1 3 = b 4 from rfl,
    show others b 1 4 = b 5 from rfl, show others b 1 5 = b 6 from rfl,
    show others b 2 0 = b 0 from rfl, show others b 2 1 = b 1 from rfl,
    show others b 2 2 = b 3 from rfl, show others b 2 3 = b 4 from rfl,
    show others b 2 4 = b 5 from rfl, show others b 2 5 = b 6 from rfl,
    show others b 3 0 = b 0 from rfl, show others b 3 1 = b 1 from rfl,
    show others b 3 2 = b 2 from rfl, show others b 3 3 = b 4 from rfl,
    show others b 3 4 = b 5 from rfl, show others b 3 5 = b 6 from rfl,
    show others b 4 0 = b 0 from rfl, show others b 4 1 = b 1 from rfl,
    show others b 4 2 = b 2 from rfl, show others b 4 3 = b 3 from rfl,
    show others b 4 4 = b 5 from rfl, show others b 4 5 = b 6 from rfl,
    show others b 5 0 = b 0 from rfl, show others b 5 1 = b 1 from rfl,
    show others b 5 2 = b 2 from rfl, show others b 5 3 = b 3 from rfl,
    show others b 5 4 = b 4 from rfl, show others b 5 5 = b 6 from rfl,
    show others b 6 0 = b 0 from rfl, show others b 6 1 = b 1 from rfl,
    show others b 6 2 = b 2 from rfl, show others b 6 3 = b 3 from rfl,
    show others b 6 4 = b 4 from rfl, show others b 6 5 = b 5 from rfl]
  ring

/-! ### Three magnitudes -/

theorem check_close : check 4 (.node 0 1 1 1 (.node 0 2 1 1 .leaf .leaf)
    (.node 0 2 1 1 (.node 1 2 1 1 .leaf .leaf) .leaf))
    (items 2 ++ [(2, [[1, -1, 0]]), (2, [[1, -1, -1]])]) = true := by decide +kernel

/-- **Three magnitudes.** -/
theorem Fd_three_le {b : Fin 3 → ℝ} (hb : ∀ j, 0 < b j) (hmono : Monotone b) :
    Fd b ≤ 1 - E3 b / 2 := by
  classical
  have h1 := Fd_mul_le orders_two b
  have h2 := weight_le_of_check (k := 3) _ _ (by decide +kernel) check_close (by decide +kernel)
    (diffs b) (diffs_nonneg hb hmono)
  rw [weight_append] at h2
  have e0 : diffs b 0 = b 0 := rfl
  have e1 : diffs b 1 = b 1 - b 0 := rfl
  have e2 : diffs b 2 = b 2 - b 1 := rfl
  have h3 : weight (diffs b) [(2, [[1, -1, 0]]), (2, [[1, -1, -1]])] = 2 * E3 b := by
    have f1 : ev [1, -1, 0] (diffs b) = 2 * b 0 - b 1 := by
      simp only [ev, zero_add, Nat.reduceAdd, e0, e1, e2]; push_cast; ring
    have f2 : ev [1, -1, -1] (diffs b) = 2 * b 0 - b 2 := by
      simp only [ev, zero_add, Nat.reduceAdd, e0, e1, e2]; push_cast; ring
    simp only [weight, List.mem_singleton, forall_eq, f1, f2, sub_pos, E3, I]
    split_ifs <;> norm_num
  norm_num [Nat.factorial] at h1 h2
  linarith

/-! ### Six and seven magnitudes -/

theorem wtD_lt {m κ v : ℕ} (h : κ * (m - 1) < 2 ^ v) (k : ℕ) : wtD m κ k < 2 ^ v := by
  unfold wtD
  cases Nat.blt (k / (m + 1)) (k % (m + 1))
  · exact Nat.two_pow_pos v
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) h

/-- A successful check bounds `Phi` at the root. -/
theorem Phi_root_le {m v Q R o h κ bound : ℕ} {T : Tree} {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j)
    (hmono : Monotone b) (hR0 : 0 < R) (hF : m.factorial < 2 ^ v) (hh : h ≤ 2 ^ v)
    (hs : R * m.factorial < 2 ^ (v + 1) - 1 + R * h) (hhF : h ≤ m.factorial)
    (hW : κ * (m - 1) < 2 ^ v) (hWs : sm (wtD m κ) (2 * R) < 2 ^ (v + 1) - 1) (hov : o < 2 ^ v)
    (ho : m + 1 ≤ o) (hO : OrdersOK m o) (hT : T.cornersLt (m + 1) = true)
    (hgo : goR v ((3 + m.factorial) * (2 * R)) R h (pkF (v + 1) (2 * R) (wtD m κ)) bound T
      (rootL (v + 1) m Q R o) = true) :
    Phi R m.factorial h (wtD m κ) (psn fun n => ev (frm (rowC m Q R o) n) (diffs b)) ≤ bound := by
  rw [pkF_eq, rootL_eq v.succ_pos (by omega)] at hgo
  rw [sm_eq] at hWs
  exact Phi_le_of_goR hR0 hF hh hs hhF (wtD_lt hW) hWs T _ (good_rowC hov ho hO) (by simp [rowC]) hT hgo _
    (diffs_nonneg hb hmono)

open Classical in
/-- For generic magnitudes a pair is close if the side condition fails. -/
theorem side_eq {m : ℕ} {b : Fin (m + 1) → ℝ} (hb : Generic b) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    (if 0 < ext b j - 2 * ext b i then (1 : ℝ) else 0) = 1 - I (ext b i) (ext b j) := by
  have hne : ext b j - 2 * ext b i ≠ 0 := by
    have hi' : min i m = i := by omega
    have hj' : min j m = j := by omega
    have h := hb.2 (fun l => if (l : ℕ) = j then 1 else if (l : ℕ) = i then -2 else 0) (fun h0 => by
      have := congrFun h0 ⟨j, by omega⟩
      simp at this)
    have e : ∑ l : Fin (m + 1), (((if (l : ℕ) = j then 1 else if (l : ℕ) = i then -2 else 0 : ℤ)) : ℝ) * b l
        = b ⟨j, by omega⟩ - 2 * b ⟨i, by omega⟩ := by
      have e1 : ∀ l : Fin (m + 1),
          (((if (l : ℕ) = j then 1 else if (l : ℕ) = i then -2 else 0 : ℤ)) : ℝ) * b l
          = (if l = ⟨j, by omega⟩ then b l else 0) + (if l = ⟨i, by omega⟩ then -2 * b l else 0) := by
        intro l
        by_cases h1 : (l : ℕ) = j
        · have : (l : ℕ) ≠ i := by omega
          simp [Fin.ext_iff, h1, hij.ne']
        · by_cases h2 : (l : ℕ) = i
          · simp [Fin.ext_iff, h2, hij.ne]
          · simp [Fin.ext_iff, h1, h2]
      rw [sum_congr rfl fun l _ => e1 l, sum_add_distrib, sum_ite_eq', sum_ite_eq']
      simp
      ring
    rw [e] at h
    simpa only [ext, hi', hj'] using h
  unfold I
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left (by linarith)]; norm_num
  · rw [ite_eq_left h, ite_eq_right (by linarith)]; norm_num

open Classical in
theorem side_sum {m κ : ℕ} {b : Fin (m + 1) → ℝ} (hb : Generic b) :
    ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
      (wtD m κ (i * (m + 1) + j) : ℝ) * (if 0 < ext b j - 2 * ext b i then 1 else 0)
    = ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
      if i < j then ((κ * (m - 1 - i) : ℕ) : ℝ) * (1 - I (ext b i) (ext b j)) else 0 := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  have h1 : (i * (m + 1) + j) / (m + 1) = i := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  have h2 : (i * (m + 1) + j) % (m + 1) = j := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [wtD, h1, h2]
  by_cases h : i < j
  · have h' : Nat.blt i j = true := by rw [Nat.blt_eq]; exact h
    rw [h', Bool.cond_true, side_eq hb h (by omega), ite_eq_left h]
  · have h' : Nat.blt i j = false := by rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; exact h
    rw [h', Bool.cond_false, ite_eq_right h, Nat.cast_zero, zero_mul]

/-- **Six magnitudes.** -/
theorem Fd_six_le' {b : Fin 6 → ℝ} (hb : Generic b) (hmono : Monotone b) : Fd b ≤ 1 + E6 b / 80 := by
  have h1 := Phi_root_le (m := 5) (v := 16) (Q := 16) (R := 96) (o := 15) (h := 60) (κ := 12)
    (bound := 1440) (T := tree6') hb.1 hmono (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
    (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) orders_six_ok corners_six' go_sixth
  have h2 := Fd_le_of_Phi b (by norm_num) (by norm_num) orders_six_ok rows_six (by decide) h1
  rw [side_sum hb] at h2
  have e0 : ext b 0 = b 0 := rfl
  have e1 : ext b 1 = b 1 := rfl
  have e2 : ext b 2 = b 2 := rfl
  have e3 : ext b 3 = b 3 := rfl
  have e4 : ext b 4 = b 4 := rfl
  have e5 : ext b 5 = b 5 := rfl
  norm_num [sum_range_succ, Nat.factorial, e0, e1, e2, e3, e4, e5] at h2
  rw [E6]
  linarith

theorem root7_eq : root7 = rootL 17 6 32 224 21 := rootL_tables tables_seven

/-- **Seven magnitudes.** -/
theorem Fd_seven_le {b : Fin 7 → ℝ} (hb : Generic b) (hmono : Monotone b) : Fd b ≤ 1 + E7 b / 40 := by
  have h0 := go_seven
  rw [root7_eq] at h0
  have h1 := Phi_root_le (m := 6) (v := 16) (Q := 32) (R := 224) (o := 21) (h := 360) (κ := 288)
    (bound := 31680) (T := tree7) hb.1 hmono (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
    (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) orders_seven_ok corners_seven h0
  have h2 := Fd_le_of_Phi b (by norm_num) (by norm_num) orders_seven_ok rows_seven (by decide) h1
  rw [side_sum hb] at h2
  have e0 : ext b 0 = b 0 := rfl
  have e1 : ext b 1 = b 1 := rfl
  have e2 : ext b 2 = b 2 := rfl
  have e3 : ext b 3 = b 3 := rfl
  have e4 : ext b 4 = b 4 := rfl
  have e5 : ext b 5 = b 5 := rfl
  have e6 : ext b 6 = b 6 := rfl
  norm_num [sum_range_succ, Nat.factorial, e0, e1, e2, e3, e4, e5, e6] at h2
  rw [E7]
  linarith

/-! ### The mean number of passages -/

theorem mono_others {m : ℕ} {c : Fin (m + 1) → ℝ} (hc : Monotone c) (i : Fin (m + 1)) :
    Monotone (others c i) := hc.comp (Fin.strictMono_succAbove i).monotone

theorem mean_three {c : Fin 3 → ℝ} (hc : Generic c) (hm : Monotone c) :
    2 * meanPass c * 3 ≤ 5 / 2 - E3 c / 2 := by
  have h := two_meanPass_succ c hc
  have h1 := Fd_three_le hc.1 hm
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) =>
    meanPass_le_of_Fd_le (M := 4) (fun m h1 h4 b hb hmono => Fd_le_one h1 h4 hb hmono) 1
      (by norm_num) (others c i) (generic_others hc i) (mono_others hm i)
  norm_num [sum_range_succ] at h h2
  linarith

theorem mean_four {c : Fin 4 → ℝ} (hc : Generic c) (hm : Monotone c) :
    2 * meanPass c * 12 ≤ 13 - E4 c / 2 := by
  have h := two_meanPass_succ c hc
  have h1 := Fd_le_one (m := 3) (by norm_num) (by norm_num) hc.1 hm
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 4))) =>
    mean_three (generic_others hc i) (mono_others hm i)
  have h3 : ∑ i, E3 (others c i) / 2 = E4 c / 2 := by rw [← sum_div, sum_E3]
  rw [← sum_mul, sum_sub_distrib, h3] at h2
  norm_num at h h2
  linarith

theorem mean_five {c : Fin 5 → ℝ} (hc : Generic c) (hm : Monotone c) :
    2 * meanPass c * 60 ≤ 77 - E5 c := by
  have h := two_meanPass_succ c hc
  have h1 := Fd_le_one (m := 4) (by norm_num) (by norm_num) hc.1 hm
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 5))) =>
    mean_four (generic_others hc i) (mono_others hm i)
  rw [← sum_mul, sum_sub_distrib, ← sum_div, sum_E4] at h2
  norm_num at h h2
  linarith

theorem mean_six {c : Fin 6 → ℝ} (hc : Generic c) (hm : Monotone c) :
    2 * meanPass c * 360 ≤ 522 - 9 / 4 * E6 c := by
  have h := two_meanPass_succ c hc
  have h1 := Fd_six_le' hc hm
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 6))) =>
    mean_five (generic_others hc i) (mono_others hm i)
  rw [← sum_mul, sum_sub_distrib, sum_E5] at h2
  norm_num at h h2
  linarith

theorem meanPass_seven {b : Fin 7 → ℝ} (hb : Generic b) (hm : Monotone b) :
    2 * meanPass b ≤ ∑ s ∈ range 7, 1 / ((s : ℝ) + 1) - 1 := by
  have h := two_meanPass_succ b hb
  have h1 := Fd_seven_le hb hm
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 7))) =>
    mean_six (generic_others hb i) (mono_others hm i)
  have h3 : ∑ i, 9 / 4 * E6 (others b i) = 9 / 4 * (4 * E7 b) := by rw [← mul_sum, sum_E6]
  rw [← sum_mul, sum_sub_distrib, h3] at h2
  norm_num [sum_range_succ] at h h2 ⊢
  linarith

end Small.Fast

open Shepp.Small Shepp.Small.Fast

/-- **Random kicks, up to seven.** For at most seven generic magnitudes in random order with random
signs the mean number of passages is at most `(1/2) (1/2 + 1/3 + … + 1/N)`. -/
theorem meanPass_le_half_harmonic_six {n : ℕ} (hn : n ≤ 6) (b : Fin (n + 1) → ℝ) (hb : Generic b) :
    meanPass b ≤ (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) / 2 := by
  rcases Nat.lt_or_eq_of_le hn with h | rfl
  · exact meanPass_le_half_harmonic_five (by omega) b hb
  · have h := meanPass_seven (generic_comp_perm hb (Tuple.sort b)) (Tuple.monotone_sort b)
    rw [meanPass_comp_perm] at h
    linarith

/-- **The exact bound for `n ≤ 6`.** For every symmetric law without atoms the expected number of
distinct real zeros of a random polynomial of degree `n ≤ 6` with independent coefficients of this
law is at most `2 (1/2 + 1/3 + … + 1/(n+1))`. -/
theorem expectedZeros_le_two_harmonic_six {n : ℕ} (hn : n ≤ 6) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0) (hsymm : μ.map (fun x => -x) = μ) :
    expectedZeros μ n ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) := by
  have : NullSingletonClass μ := ⟨hatom⟩
  have h := expectedZeros_le μ hsymm fun b hb => meanPass_le_half_harmonic_six hn b hb
  linarith

/-- Degree six: at most `223/70`. -/
theorem expectedZeros_six_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0)
    (hsymm : μ.map (fun x => -x) = μ) : expectedZeros μ 6 ≤ 223 / 70 := by
  refine (expectedZeros_le_two_harmonic_six le_rfl μ hatom hsymm).trans (le_of_eq ?_)
  norm_num [sum_range_succ]

end Shepp
