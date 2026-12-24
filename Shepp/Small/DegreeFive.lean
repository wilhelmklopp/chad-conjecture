import Shepp.Small.Main
import Shepp.Small.CertificateSix

/-!
# The exact bound in degree five

For six magnitudes the increment `Fd b` can exceed one, but `Fd b + 2 * A ≤ 3`, where `A` is the
mean of `Fd` over the 20 choices of three magnitudes (`Fd_six_le`). Removing the magnitudes one at a
time, the increments for three and for six magnitudes enter twice the mean number of passages as
`A / 3 + Fd b / 6`, which is at most `1/3 + 1/6`, as if both were at most one.
-/

open MeasureTheory Finset

namespace Shepp

namespace Small.Fast

/-! ### Values of forms with inserted zeros -/

theorem ev_congr : ∀ {l : List ℤ} {B B' : ℕ → ℝ}, (∀ j < l.length, B j = B' j) → ev l B = ev l B'
  | [], _, _, _ => rfl
  | c :: l, B, B', h => by
    rw [ev, ev, h 0 (by simp), ev_congr fun j hj => h (j + 1) (by simpa using hj)]

theorem ev_ins_ext {m : ℕ} (b : Fin (m + 2) → ℝ) (i : Fin (m + 2)) {l : List ℤ}
    (hl : l.length = m + 1) : ev (ins 0 i l) (ext b) = ev l (ext (others b i)) := by
  rw [ev_ins _ _ _ _ (by rw [hl]; omega)]
  push_cast
  rw [zero_mul, zero_add]
  refine ev_congr fun j hj => ?_
  rw [hl] at hj
  rw [ext_others b i ⟨j, hj⟩, ext]
  congr 1
  ext
  simp only
  omega

theorem ev_sfx_diffs {m : ℕ} (b : Fin (m + 1) → ℝ) (l : List ℤ) :
    ev (sfx l) (diffs b) = ev l (ext b) := by
  rw [ev_sfx]; simp only [sum_diffs]

/-- `b` without the three magnitudes given by `t`. -/
def drop3 (b : Fin 6 → ℝ) (t : Fin 6 × Fin 5 × Fin 4) : Fin 3 → ℝ :=
  others (others (others b t.1) t.2.1) t.2.2

theorem ev_ins3 (b : Fin 6 → ℝ) (t : Fin 6 × Fin 5 × Fin 4) {l : List ℤ} (hl : l.length = 3) :
    ev (ins3 (t.1, t.2.1, t.2.2) l) (diffs b) = ev (sfx l) (diffs (drop3 b t)) := by
  rw [ins3, ev_sfx_diffs, ev_sfx_diffs, ev_ins_ext b _ (by simp [length_ins, hl]),
    ev_ins_ext _ _ (by simp [length_ins, hl]), ev_ins_ext _ _ hl]
  rfl

/-! ### Reversed orders -/

/-- The reversed order. -/
def rev (m : ℕ) (r : List ℤ) : List ℤ := r.map fun c => (m : ℤ) + 1 - c

theorem ind_rev (x : ℕ → ℝ) (m i : ℕ) (s r : List ℤ) :
    ind x (forms m i s (rev m r)) = ind x (forms m i s r) := by
  have h1 : List.zipWith (· * ·) s (rev m r)
      = List.zipWith (fun a c => a * ((m : ℤ) + 1 - c)) s r := by
    rw [rev, List.zipWith_map_right]
  have h2 : List.zipWith (fun a c => a * ((m : ℤ) + 1 - c)) s (rev m r)
      = List.zipWith (· * ·) s r := by
    rw [rev, List.zipWith_map_right]
    simp only [sub_sub_cancel]
  unfold ind forms
  rw [h1, h2]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  congr 1
  apply propext
  tauto

theorem sum_orders (x : ℕ → ℝ) {m : ℕ} {H : List (List ℤ)}
    (hH : (orders m).Perm (H ++ H.map (rev m))) (i : ℕ) (s : List ℤ) :
    ((orders m).map fun r => ind x (forms m i s r)).sum
      = 2 * (H.map fun r => ind x (forms m i s r)).sum := by
  rw [(hH.map _).sum_eq, List.map_append, List.sum_append, List.map_map, two_mul]
  congr 2
  exact List.map_congr_left fun r _ => ind_rev x m i s r

theorem half_two : (orders 2).Perm ([[1, 2]] ++ [[1, 2]].map (rev 2)) := by decide +kernel

theorem half_five : (orders 5).Perm (half5 ++ half5.map (rev 5)) := by decide +kernel

theorem orders_five : OrdersComplete 5 := by unfold OrdersComplete; decide +kernel

/-! ### The weights of the two parts -/

theorem weight_map_const {α : Type*} (x : ℕ → ℝ) (w : ℕ) (L : List α) (F : α → List (List ℤ)) :
    weight x (L.map fun a => (w, F a)) = w * (L.map fun a => ind x (F a)).sum := by
  classical
  induction L with
  | nil => simp [weight]
  | cons a L ih =>
    simp only [List.map_cons, weight, ih, List.sum_cons, ind]
    split_ifs <;> ring

theorem weight_items (x : ℕ → ℝ) (m : ℕ) : weight x (items m) = ((List.range (m + 1)).map fun i =>
    ((signs m).map fun s => ((orders m).map fun r => ind x (forms m i s r)).sum).sum).sum := by
  simp only [items, weight_flatMap, weight_map]

theorem weight_big (x : ℕ → ℝ) : weight x big = weight x (items 5) := by
  simp only [weight_items, sum_orders x half_five, big, weight_flatMap, weight_map_const]
  norm_num

/-- The three magnitudes to be removed, as places. -/
def removalsFin : List (Fin 6 × Fin 5 × Fin 4) :=
  ((List.finRange 6).flatMap fun i => (List.finRange 5).flatMap fun j =>
    (List.finRange 4).map fun l => (i, j, l)).filter
      fun t => t.2.1.val < t.1.val ∧ t.2.2.val < t.2.1.val

theorem removals_eq : removals = removalsFin.map fun t => (t.1.val, t.2.1.val, t.2.2.val) := by
  decide +kernel

theorem weight_small (b : Fin 6 → ℝ) : weight (diffs b) small
    = 48 * (removalsFin.map fun t => weight (diffs (drop3 b t)) (items 2)).sum := by
  have h : ∀ (t : Fin 6 × Fin 5 × Fin 4) (i : ℕ), ∀ s ∈ signs 2,
      ind (diffs b) ((pre 2 i s [1, 2]).map (ins3 (t.1, t.2.1, t.2.2)))
        = ind (diffs (drop3 b t)) (forms 2 i s [1, 2]) := by
    intro t i s hs
    have hs' := length_signs s hs
    have hp : ∀ l ∈ pre 2 i s [1, 2], l.length = 3 := by
      intro l hl
      simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> simp [length_ins, hs']
    change _ = ind _ ((pre 2 i s [1, 2]).map sfx)
    unfold ind
    simp only [List.forall_mem_map]
    congr 1
    exact propext (forall₂_congr fun l hl => by rw [ev_ins3 b t (hp l hl)])
  rw [small, removals_eq, weight_flatMap, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [Function.comp, weight_flatMap, weight_items, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [weight_map_const, sum_orders _ half_two]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  rw [h t i s hs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

/-! ### The inequality for six magnitudes -/

/-- Each choice of three magnitudes comes from six orders of removing the other three. -/
theorem removals_count : (univ : Finset (Fin 6 × Fin 5 × Fin 4)).val.map
      (fun t (k : Fin 3) => t.1.succAbove (t.2.1.succAbove (t.2.2.succAbove k)))
    = 6 • (removalsFin : Multiset (Fin 6 × Fin 5 × Fin 4)).map
      (fun t (k : Fin 3) => t.1.succAbove (t.2.1.succAbove (t.2.2.succAbove k))) := by
  decide +kernel

theorem sum_drop3 (b : Fin 6 → ℝ) (G : (Fin 3 → ℝ) → ℝ) :
    ∑ i, ∑ j, ∑ l, G (others (others (others b i) j) l)
      = 6 * (removalsFin.map fun t => G (drop3 b t)).sum := by
  have h := congrArg (fun M => (M.map fun f : Fin 3 → Fin 6 => G (b ∘ f)).sum) removals_count
  simp only [Multiset.map_map, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_coe,
    Multiset.sum_coe, nsmul_eq_mul] at h
  calc _ = ∑ t : Fin 6 × Fin 5 × Fin 4, G (drop3 b t) := by
        simp only [Fintype.sum_prod_type]; rfl
    _ = _ := h

/-- **Six magnitudes.** The triple sum meets each of the 20 choices of three magnitudes six times,
so divided by 120 it is the mean `A` over these choices, and this says `Fd b + 2 * A ≤ 3`. -/
theorem Fd_six_le {b : Fin 6 → ℝ} (hb : ∀ j, 0 < b j) (hmono : Monotone b) :
    Fd b + 2 * ((∑ i, ∑ j, ∑ l, Fd (others (others (others b i) j) l)) / 120) ≤ 3 := by
  have h1 := Fd_mul_le orders_five b
  have h2 := weight_six_le (diffs_nonneg hb hmono)
  rw [weight_append, weight_big, weight_small] at h2
  have h3 : (removalsFin.map fun t => Fd (drop3 b t)).sum * 4
      ≤ (removalsFin.map fun t => weight (diffs (drop3 b t)) (items 2)).sum := by
    rw [← List.sum_map_mul_right]
    refine List.sum_le_sum fun t _ => ?_
    have := Fd_mul_le orders_two (drop3 b t)
    norm_num [Nat.factorial] at this
    linarith
  rw [sum_drop3 b Fd]
  norm_num [Nat.factorial] at h1
  linarith

/-! ### The mean number of passages -/

theorem two_meanPass_succ {m : ℕ} (b : Fin (m + 2) → ℝ) (hb : Generic b) :
    2 * meanPass b * ((m : ℝ) + 2) = ∑ i, 2 * meanPass (others b i) + Fd b := by
  rw [meanPass_succ (by omega : 1 ≤ m + 1) b hb, ← mul_sum]
  push_cast
  have : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem meanPass_six {b : Fin 6 → ℝ} (hb : Generic b) (hmono : Monotone b) :
    2 * meanPass b ≤ ∑ s ∈ range 6, 1 / ((s : ℝ) + 1) - 1 := by
  have mono : ∀ {m : ℕ} {c : Fin (m + 1) → ℝ}, Monotone c → ∀ i, Monotone (others c i) :=
    fun hc i => hc.comp (Fin.strictMono_succAbove i).monotone
  have h3 : ∀ c : Fin 3 → ℝ, Generic c → Monotone c → 2 * meanPass c * 3 ≤ 3 / 2 + Fd c := by
    intro c hc hm
    have h := two_meanPass_succ c hc
    have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) =>
      meanPass_le_of_Fd_le (M := 4) (fun m h1 h4 b hb hmono => Fd_le_one h1 h4 hb hmono) 1
        (by norm_num) (others c i) (generic_others hc i) (mono hm i)
    norm_num [sum_range_succ] at h h2
    linarith
  have h4 : ∀ c : Fin 4 → ℝ, Generic c → Monotone c →
      2 * meanPass c * 12 ≤ 9 + ∑ l, Fd (others c l) := by
    intro c hc hm
    have h := two_meanPass_succ c hc
    have h1 := Fd_le_one (m := 3) (by norm_num) (by norm_num) hc.1 hm
    have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 4))) =>
      h3 (others c i) (generic_others hc i) (mono hm i)
    rw [← sum_mul, sum_add_distrib] at h2
    norm_num at h h2
    linarith
  have h5 : ∀ c : Fin 5 → ℝ, Generic c → Monotone c →
      2 * meanPass c * 60 ≤ 57 + ∑ j, ∑ l, Fd (others (others c j) l) := by
    intro c hc hm
    have h := two_meanPass_succ c hc
    have h1 := Fd_le_one (m := 4) (by norm_num) (by norm_num) hc.1 hm
    have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 5))) =>
      h4 (others c i) (generic_others hc i) (mono hm i)
    rw [← sum_mul, sum_add_distrib] at h2
    norm_num at h h2
    linarith
  have h := two_meanPass_succ b hb
  have h1 := Fd_six_le hb.1 hmono
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 6))) =>
    h5 (others b i) (generic_others hb i) (mono hmono i)
  rw [← sum_mul, sum_add_distrib] at h2
  norm_num [sum_range_succ] at h h2 ⊢
  linarith

end Small.Fast

open Shepp.Small Shepp.Small.Fast

/-- **Random kicks, up to six.** For at most six generic magnitudes in random order with random
signs the mean number of passages is at most `(1/2) (1/2 + 1/3 + … + 1/N)`. -/
theorem meanPass_le_half_harmonic_five {n : ℕ} (hn : n ≤ 5) (b : Fin (n + 1) → ℝ) (hb : Generic b) :
    meanPass b ≤ (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) / 2 := by
  rcases Nat.lt_or_eq_of_le hn with h | rfl
  · exact meanPass_le_half_harmonic (by omega) b hb
  · have h := meanPass_six (generic_comp_perm hb (Tuple.sort b)) (Tuple.monotone_sort b)
    rw [meanPass_comp_perm] at h
    linarith

/-- **The exact bound for `n ≤ 5`.** For every symmetric law without atoms the expected number of
distinct real zeros of a random polynomial of degree `n ≤ 5` with independent coefficients of this
law is at most `2 (1/2 + 1/3 + … + 1/(n+1))`. -/
theorem expectedZeros_le_two_harmonic_five {n : ℕ} (hn : n ≤ 5) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0) (hsymm : μ.map (fun x => -x) = μ) :
    expectedZeros μ n ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) := by
  have : NullSingletonClass μ := ⟨hatom⟩
  have h := expectedZeros_le μ hsymm fun b hb => meanPass_le_half_harmonic_five hn b hb
  linarith

/-- Degree five: at most `29/10`. -/
theorem expectedZeros_five_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0)
    (hsymm : μ.map (fun x => -x) = μ) : expectedZeros μ 5 ≤ 29 / 10 := by
  refine (expectedZeros_le_two_harmonic_five le_rfl μ hatom hsymm).trans (le_of_eq ?_)
  norm_num [sum_range_succ]

end Shepp
