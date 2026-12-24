import Shepp.Signs.Count

/-!
# Random signs: the sum of the increments

`sum_U_le`: `∑_{m = 1}^n U m / (m + 1) ≤ ∑_{s < n} 1 / (s + 2)`.

With `c n = C(n, ⌊n/2⌋) / 2 ^ n` and `E p` the mean of `c² (|A|)` over the subsets `A` of a set with `p`
elements, the counts of `Count.lean` give
* `U (2 h) ≤ (2 h + 1) c (2 h) / h`, and `U (2 h) = 0` for odd `h`;
* `U (2 p + 1) ≤ (p + 1) (7/5 * E p + 5/7 * E (p / 2)) / 2`.
For `m < 160` these bounds are compared with a small table in the kernel. For `m ≥ 160` they give
`U (4 q) ≤ 0.13`, `U (4 q + 2) = 0` and `U (odd) ≤ 1.92`, and the terms are added in blocks of four.
-/

open Finset

namespace Shepp.Signs

/-! ### The central binomial probability -/

/-- The biggest binomial probability. -/
noncomputable def c (n : ℕ) : ℝ := (n.choose (n / 2) : ℝ) / 2 ^ n

lemma c_nonneg (n : ℕ) : 0 ≤ c n := by unfold c; positivity

lemma central_sq (j : ℕ) : (Nat.centralBinom j : ℝ) ^ 2 * (3 * j + 1) ≤ 16 ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
    have h1 : ((n : ℝ) + 1) * Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : ((n : ℝ) + 1) ^ 2 * ((Nat.centralBinom (n + 1) : ℝ) ^ 2 * (3 * ((n + 1 : ℕ) : ℝ) + 1)) ≤
        ((n : ℝ) + 1) ^ 2 * 16 ^ (n + 1) := by
      calc ((n : ℝ) + 1) ^ 2 * ((Nat.centralBinom (n + 1) : ℝ) ^ 2 * (3 * ((n + 1 : ℕ) : ℝ) + 1))
          = (((n : ℝ) + 1) * Nat.centralBinom (n + 1)) ^ 2 * (3 * n + 4) := by push_cast; ring
        _ = (Nat.centralBinom n : ℝ) ^ 2 * (4 * (2 * n + 1) ^ 2 * (3 * n + 4)) := by rw [h1]; ring
        _ ≤ (Nat.centralBinom n : ℝ) ^ 2 * (16 * (n + 1) ^ 2 * (3 * n + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            nlinarith
        _ = 16 * (n + 1) ^ 2 * ((Nat.centralBinom n : ℝ) ^ 2 * (3 * n + 1)) := by ring
        _ ≤ 16 * (n + 1) ^ 2 * 16 ^ n := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 (by positivity)

lemma c_even (j : ℕ) : c (2 * j) = (Nat.centralBinom j : ℝ) / 4 ^ j := by
  unfold c
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
  norm_num

lemma c_even_sq (j : ℕ) : c (2 * j) ^ 2 ≤ 1 / (3 * j + 1) := by
  rw [c_even, div_pow, ← pow_mul, mul_comm j 2, pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have := central_sq j
  norm_num
  linarith

lemma c_odd (j : ℕ) : c (2 * j + 1) = c (2 * (j + 1)) := by
  rw [c_even]
  unfold c
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : Nat.centralBinom (j + 1) = 2 * (2 * j + 1).choose j := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.choose_succ_succ,
      Nat.choose_symm_of_eq_add (show 2 * j + 1 = j + (j + 1) by ring)]
    simp only [Nat.succ_eq_add_one]
    ring
  rw [h1, h2, pow_succ (4 : ℝ), pow_succ (2 : ℝ), pow_mul]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  norm_num
  ring

lemma c_sq_le (n : ℕ) : c n ^ 2 ≤ 2 / (3 * n + 2) := by
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · refine (c_even_sq j).trans (le_of_eq ?_)
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  · rw [c_odd]
    refine (c_even_sq (j + 1)).trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-! ### Means over subsets -/

/-- The mean of `c (|A|) ^ 2` over the subsets `A` of a set with `p` elements. -/
noncomputable def E (p : ℕ) : ℝ := (∑ j ∈ range (p + 1), (p.choose j : ℝ) * c j ^ 2) / 2 ^ p

lemma sum_powerset_c {α : Type*} (W : Finset α) : ∑ A ∈ W.powerset, c #A ^ 2 = 2 ^ #W * E #W := by
  rw [Finset.sum_powerset_apply_card (fun j => c j ^ 2), E, mul_div_cancel₀ _ (by positivity)]
  simp only [nsmul_eq_mul]

lemma sum_powerset_inter {α : Type*} [DecidableEq α] (g : ℕ → ℝ) (W T : Finset α) (hd : Disjoint W T) :
    ∑ A ∈ (W ∪ T).powerset, g #(A ∩ W) = 2 ^ #T * ∑ A ∈ W.powerset, g #A := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.union_empty, Finset.card_empty, pow_zero, one_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.inter_eq_left.2 (Finset.mem_powerset.1 hA)]
  | insert a T ha ih =>
    rw [Finset.disjoint_insert_right] at hd
    have h1 : a ∉ W ∪ T := by simp [hd.1, ha]
    rw [Finset.union_insert, Finset.sum_powerset_insert h1]
    simp only [Finset.insert_inter_of_notMem hd.1]
    rw [ih hd.2, Finset.card_insert_of_notMem ha, pow_succ]
    ring

lemma sum_c_compl (p : ℕ) : ∑ A : Finset (Fin p), c #Aᶜ ^ 2 = 2 ^ p * E p := by
  rw [Fintype.sum_bijective compl compl_bijective (fun A : Finset (Fin p) => c #Aᶜ ^ 2)
    (fun A => c #A ^ 2) fun _ => rfl]
  have := sum_powerset_c (univ : Finset (Fin p))
  rwa [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this

lemma sum_c_big (p : ℕ) : ∑ A : Finset (Fin p), c #(A ∩ big p) ^ 2 = 2 ^ p * E (p / 2) := by
  have h := sum_powerset_inter (fun j => c j ^ 2) (big p) (big p)ᶜ disjoint_compl_right
  rw [Finset.union_compl, Finset.powerset_univ, sum_powerset_c, Finset.card_compl, Fintype.card_fin,
    card_big] at h
  rw [h, ← mul_assoc, ← pow_add]
  congr 2
  omega

/-! ### The bounds for `U` -/

lemma U_odd (p : ℕ) : U (2 * p + 1) ≤ ((p : ℝ) + 1) * (7 / 5 * E p + 5 / 7 * E (p / 2)) / 2 := by
  have h1 : (cntOne (2 * p + 1) : ℝ) ≤ ∑ A : Finset (Fin p), 2 ^ p * (c #Aᶜ * c #(A ∩ big p)) := by
    have h : (cntOne (2 * p + 1) : ℝ) ≤ _ := Nat.cast_le.2 (cntOne_le p)
    refine h.trans (le_of_eq ?_)
    push_cast
    refine Finset.sum_congr rfl fun A _ => ?_
    have h2 : p = #Aᶜ + #(A \ big p) + #(A ∩ big p) := by
      have := Finset.card_sdiff_add_card_inter A (big p)
      have h3 := Finset.card_add_card_compl A
      rw [Fintype.card_fin] at h3
      omega
    have h4 : (2 : ℝ) ^ p = 2 ^ #Aᶜ * 2 ^ #(A \ big p) * 2 ^ #(A ∩ big p) := by
      rw [← pow_add, ← pow_add, ← h2]
    rw [h4]
    unfold c
    field_simp
  have h2 : ∑ A : Finset (Fin p), (2 : ℝ) ^ p * (c #Aᶜ * c #(A ∩ big p)) ≤
      ∑ A : Finset (Fin p), (2 : ℝ) ^ p * (7 / 10 * c #Aᶜ ^ 2 + 5 / 14 * c #(A ∩ big p) ^ 2) := by
    refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg (7 * c #Aᶜ - 5 * c #(A ∩ big p))]
  have h2' : ∑ A : Finset (Fin p), (2 : ℝ) ^ p * (7 / 10 * c #Aᶜ ^ 2 + 5 / 14 * c #(A ∩ big p) ^ 2) =
      2 ^ p * (7 / 10 * (2 ^ p * E p) + 5 / 14 * (2 ^ p * E (p / 2))) := by
    rw [← sum_c_compl p, ← sum_c_big p, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
  have h3 := h1.trans (h2.trans_eq h2')
  unfold U
  rw [ite_eq_right (by simp), div_le_iff₀ (by positivity)]
  push_cast
  have h4 : (2 : ℝ) ^ (2 * p + 1) = 2 * (2 ^ p * 2 ^ p) := by ring
  rw [h4]
  have h5 : (0 : ℝ) ≤ 2 * ((p : ℝ) + 1) := by positivity
  have h6 := mul_le_mul_of_nonneg_left h3 h5
  linarith

lemma U_even_odd {h : ℕ} (hh : Odd h) : U (2 * h) = 0 := by
  unfold U
  rw [ite_eq_left (by simp), cntZero_odd hh]
  simp

lemma U_even {h : ℕ} (hh : 1 ≤ h) : U (2 * h) ≤ (2 * h + 1) * c (2 * h) / h := by
  have h0 : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : (h : ℝ) * cntZero (2 * h) ≤ (2 * h).choose h := by exact_mod_cast cntZero_mul_le h
  unfold U c
  rw [ite_eq_left (by simp), Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), le_div_iff₀ h0]
  push_cast
  calc (2 * (h : ℝ) + 1) * cntZero (2 * h) / 2 ^ (2 * h) * h
      = (2 * (h : ℝ) + 1) * (h * cntZero (2 * h)) / 2 ^ (2 * h) := by ring
    _ ≤ (2 * (h : ℝ) + 1) * (2 * h).choose h / 2 ^ (2 * h) := by gcongr
    _ = _ := by ring

/-! ### Bounds for big lengths -/

lemma sum_choose_shift (p r : ℕ) : ∑ j ∈ range (p + 1), ((p + r).choose (j + r) : ℝ) ≤ 2 ^ (p + r) := by
  have h1 : ∑ j ∈ range (p + 1), (p + r).choose (j + r) ≤ 2 ^ (p + r) := by
    have h2 := Finset.sum_range_add (fun i => (p + r).choose i) r (p + 1)
    rw [show r + (p + 1) = p + r + 1 by ring, Nat.sum_range_choose] at h2
    rw [h2, Finset.sum_congr rfl fun j _ => by rw [add_comm j r]]
    exact Nat.le_add_left _ _
  exact_mod_cast h1

lemma choose_shift (p j : ℕ) : (p.choose j : ℝ) / (j + 1) = ((p + 1).choose (j + 1) : ℝ) / (p + 1) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have := Nat.add_one_mul_choose_eq p j
  have h : ((p : ℝ) + 1) * p.choose j = (p + 1).choose (j + 1) * (j + 1) := by exact_mod_cast this
  linarith

lemma frac_le (n : ℕ) : (2 : ℝ) / (3 * n + 2) ≤
    2 / 3 * (1 / (n + 1)) + 2 / 9 * (1 / ((n + 1) * (n + 2))) +
      4 / 3 * (1 / ((n + 1) * (n + 2) * (n + 3))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h : 2 / 3 * (1 / ((n : ℝ) + 1)) + 2 / 9 * (1 / ((n + 1) * (n + 2))) +
      4 / 3 * (1 / ((n + 1) * (n + 2) * (n + 3))) - 2 / (3 * n + 2) =
      28 * n / (9 * ((n + 1) * (n + 2) * (n + 3) * (3 * n + 2))) := by
    field_simp
    ring
  have : 0 ≤ 28 * (n : ℝ) / (9 * ((n + 1) * (n + 2) * (n + 3) * (3 * n + 2))) := by positivity
  linarith

lemma E_le (p : ℕ) : ((p : ℝ) + 1) * E p ≤ 4 / 3 + 8 / 9 / (p + 2) + 32 / 3 / ((p + 2) * (p + 3)) := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have e1 : ∀ j : ℕ, (p.choose j : ℝ) * (1 / (j + 1)) = ((p + 1).choose (j + 1) : ℝ) / (p + 1) := by
    intro j; rw [← choose_shift]; ring
  have e2 : ∀ j : ℕ, (p.choose j : ℝ) * (1 / ((j + 1) * (j + 2))) =
      ((p + 2).choose (j + 2) : ℝ) / ((p + 1) * (p + 2)) := by
    intro j
    have h := choose_shift (p + 1) (j + 1)
    push_cast at h
    calc (p.choose j : ℝ) * (1 / ((j + 1) * (j + 2))) = p.choose j / (j + 1) / (j + 1 + 1) := by
          rw [div_div]; ring
      _ = ((p + 1).choose (j + 1) : ℝ) / (j + 1 + 1) / (p + 1) := by rw [choose_shift]; ring
      _ = _ := by rw [h, div_div]; ring
  have e3 : ∀ j : ℕ, (p.choose j : ℝ) * (1 / ((j + 1) * (j + 2) * (j + 3))) =
      ((p + 3).choose (j + 3) : ℝ) / ((p + 1) * (p + 2) * (p + 3)) := by
    intro j
    have h := choose_shift (p + 2) (j + 2)
    push_cast at h
    calc (p.choose j : ℝ) * (1 / ((j + 1) * (j + 2) * (j + 3)))
        = p.choose j * (1 / ((j + 1) * (j + 2))) / (j + 2 + 1) := by
          rw [mul_div_assoc, div_div]; ring
      _ = ((p + 2).choose (j + 2) : ℝ) / (j + 2 + 1) / ((p + 1) * (p + 2)) := by rw [e2]; ring
      _ = _ := by rw [h, div_div]; ring
  have h1 : ∑ j ∈ range (p + 1), (p.choose j : ℝ) * c j ^ 2 ≤
      2 / 3 * (2 ^ (p + 1) / (p + 1)) + 2 / 9 * (2 ^ (p + 2) / ((p + 1) * (p + 2))) +
        4 / 3 * (2 ^ (p + 3) / ((p + 1) * (p + 2) * (p + 3))) := by
    calc ∑ j ∈ range (p + 1), (p.choose j : ℝ) * c j ^ 2
        ≤ ∑ j ∈ range (p + 1), (2 / 3 * (((p + 1).choose (j + 1) : ℝ) / (p + 1)) +
            2 / 9 * (((p + 2).choose (j + 2) : ℝ) / ((p + 1) * (p + 2))) +
            4 / 3 * (((p + 3).choose (j + 3) : ℝ) / ((p + 1) * (p + 2) * (p + 3)))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← e1, ← e2, ← e3]
          have := mul_le_mul_of_nonneg_left ((c_sq_le j).trans (frac_le j))
            (Nat.cast_nonneg (α := ℝ) (p.choose j))
          linarith
      _ = 2 / 3 * ((∑ j ∈ range (p + 1), ((p + 1).choose (j + 1) : ℝ)) / (p + 1)) +
            2 / 9 * ((∑ j ∈ range (p + 1), ((p + 2).choose (j + 2) : ℝ)) / ((p + 1) * (p + 2))) +
            4 / 3 * ((∑ j ∈ range (p + 1), ((p + 3).choose (j + 3) : ℝ)) /
              ((p + 1) * (p + 2) * (p + 3))) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      _ ≤ _ := by
          gcongr
          · exact sum_choose_shift p 1
          · exact sum_choose_shift p 2
          · exact sum_choose_shift p 3
  have h2 : E p ≤ (2 / 3 * (2 ^ (p + 1) / (p + 1)) + 2 / 9 * (2 ^ (p + 2) / ((p + 1) * (p + 2))) +
        4 / 3 * (2 ^ (p + 3) / ((p + 1) * (p + 2) * (p + 3)))) / 2 ^ p := by
    unfold E
    gcongr
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [pow_succ, pow_succ, pow_succ]
  field_simp
  ring

lemma E_nonneg (p : ℕ) : 0 ≤ E p := by unfold E; positivity

lemma E_le_of {a p : ℕ} (h : a ≤ p) :
    ((p : ℝ) + 1) * E p ≤ 4 / 3 + 8 / 9 / (a + 2) + 32 / 3 / ((a + 2) * (a + 3)) := by
  have : (a : ℝ) ≤ p := by exact_mod_cast h
  refine (E_le p).trans ?_
  gcongr

lemma U_odd_le {p : ℕ} (hp : 80 ≤ p) : U (2 * p + 1) ≤ 192 / 100 := by
  have h1 := E_le_of hp
  have h2 := E_le_of (show 40 ≤ p / 2 by omega)
  have h3 : (p : ℝ) + 1 ≤ 2 * (((p / 2 : ℕ) : ℝ) + 1) := by
    have : p + 1 ≤ 2 * (p / 2 + 1) := by omega
    exact_mod_cast this
  have h4 := mul_le_mul_of_nonneg_right h3 (E_nonneg (p / 2))
  have h5 := U_odd p
  norm_num at h1 h2
  linarith

lemma U_four_le {q : ℕ} (hq : 40 ≤ q) : U (4 * q) ≤ 13 / 100 := by
  have hq' : (40 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 := U_even (h := 2 * q) (by omega)
  rw [show 2 * (2 * q) = 4 * q by ring] at h1
  have h2 := c_even_sq (2 * q)
  rw [show 2 * (2 * q) = 4 * q by ring] at h2
  push_cast at h1 h2
  have h3 : c (4 * q) ≤ 645 / 10000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    refine h2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * (2 * q) + 1 by positivity)
  linarith

lemma U_two (q : ℕ) : U (4 * q + 2) = 0 := by
  rw [show 4 * q + 2 = 2 * (2 * q + 1) by ring]
  exact U_even_odd (by simp)

/-! ### The table for small lengths -/

/-- Sums by recursion, for the kernel. -/
def sumTo {β : Type} [Zero β] [Add β] (f : ℕ → β) : ℕ → β
  | 0 => 0
  | n + 1 => sumTo f n + f n

lemma sumTo_eq {β : Type} [AddCommMonoid β] (f : ℕ → β) (n : ℕ) : sumTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- Binomials by one division, for the kernel. -/
def ch (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

lemma ch_eq (n k : ℕ) : ch n k = n.choose k := (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- `8 ^ p * E p`. -/
def S (p : ℕ) : ℕ := sumTo (fun j => ch p j * ch j (j / 2) ^ 2 * 4 ^ (p - j)) (p + 1)

lemma E_eq (p : ℕ) : E p = S p / 8 ^ p := by
  rw [E, S, sumTo_eq, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ p := by have := Finset.mem_range.1 hj; omega
  rw [ch_eq, ch_eq, c]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj'
  rw [Nat.add_sub_cancel_left, div_pow, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow, pow_add (4 : ℝ),
    ← pow_mul, mul_comm j 2, pow_mul]
  norm_num
  field_simp

/-- Upper bounds for `1000 * U m`, `m < 160`. -/
def tab (m : ℕ) : ℕ :=
  if m < 24 then
    [0, 1000, 0, 1590, 938, 1589, 0, 1818, 616, 1701, 0, 1851, 489, 1733, 0, 1847, 418, 1745, 0, 1837,
      371, 1752, 0, 1828].getD m 0
  else [336, 1790, 0, 1821].getD (m % 4) 0

lemma tab_odd : ∀ p < 80, p ≠ 0 →
    1000 * ((p + 1) * (49 * S p * 8 ^ (p / 2) + 25 * S (p / 2) * 8 ^ p)) ≤
      tab (2 * p + 1) * (70 * (8 ^ p * 8 ^ (p / 2))) := by
  decide +kernel

lemma tab_even : ∀ q < 40, q ≠ 0 →
    1000 * ((4 * q + 1) * ch (4 * q) (2 * q)) ≤ tab (4 * q) * (2 * q * 2 ^ (4 * q)) := by
  decide +kernel

lemma cntOne_one : cntOne 1 ≤ 1 := by decide +kernel

lemma U_le_tab {m : ℕ} (h1 : 1 ≤ m) (h2 : m < 160) : U m ≤ tab m / 1000 := by
  rcases Nat.even_or_odd' m with ⟨h, rfl | rfl⟩
  · rcases Nat.even_or_odd' h with ⟨q, rfl | rfl⟩
    · have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have h3 := U_even (h := 2 * q) (by omega)
      have h4 := tab_even q (by omega) (by omega)
      rw [ch_eq] at h4
      have h5 : (1000 : ℝ) * ((4 * q + 1) * (4 * q).choose (2 * q)) ≤
          tab (4 * q) * (2 * q * 2 ^ (4 * q)) := by exact_mod_cast h4
      refine h3.trans ?_
      rw [show 2 * (2 * q) = 4 * q by ring, c, show 4 * q / 2 = 2 * q by omega]
      push_cast
      rw [mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · rw [U_even_odd (by simp)]
      positivity
  · rcases Nat.eq_zero_or_pos h with rfl | hp
    · have h4 : tab (2 * 0 + 1) = 1000 := rfl
      rw [h4]
      simp only [mul_zero, zero_add, U]
      rw [ite_eq_right (by decide)]
      norm_num
      exact cntOne_one
    · have h4 := tab_odd h (by omega) (by omega)
      have h5 : (1000 : ℝ) * ((h + 1) * (49 * S h * 8 ^ (h / 2) + 25 * S (h / 2) * 8 ^ h)) ≤
          tab (2 * h + 1) * (70 * (8 ^ h * 8 ^ (h / 2))) := by exact_mod_cast h4
      refine (U_odd h).trans ?_
      rw [E_eq, E_eq]
      have h6 : ((h : ℝ) + 1) * (7 / 5 * (S h / 8 ^ h) + 5 / 7 * (S (h / 2) / 8 ^ (h / 2))) / 2 =
          ((h + 1) * (49 * S h * 8 ^ (h / 2) + 25 * S (h / 2) * 8 ^ h)) / (70 * (8 ^ h * 8 ^ (h / 2))) := by
        field_simp
        ring
      rw [h6, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith

/-! ### Partial sums -/

/-- The partial sums. -/
noncomputable def D (n : ℕ) : ℝ := ∑ i ∈ range n, (1 - U (i + 1)) / ((i : ℝ) + 2)

/-- Lower bounds for the partial sums, times `10 ^ 9`. -/
def T (n : ℕ) : ℤ := sumTo (fun i => (1000 - (tab (i + 1) : ℤ)) * 1000000 / ((i : ℤ) + 2)) n

lemma T_nonneg : ∀ n < 160, 0 ≤ T n := by decide +kernel

lemma T_end : 10000000 ≤ T 159 := by decide +kernel

lemma T_le {n : ℕ} (hn : n < 160) : (T n : ℝ) / 1000000000 ≤ D n := by
  rw [T, sumTo_eq, D, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have h1 := U_le_tab (show 1 ≤ i + 1 by omega) (by omega)
  have h2 : ((((1000 - (tab (i + 1) : ℤ)) * 1000000 / ((i : ℤ) + 2) : ℤ)) : ℝ) * ((i : ℝ) + 2) ≤
      (1000 - (tab (i + 1) : ℝ)) * 1000000 := by
    exact_mod_cast Int.ediv_mul_le ((1000 - (tab (i + 1) : ℤ)) * 1000000) (show (i : ℤ) + 2 ≠ 0 by omega)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

lemma D_succ (n : ℕ) : D (n + 1) = D n + (1 - U (n + 1)) / ((n : ℝ) + 2) := Finset.sum_range_succ _ _

/-- One block of four. -/
lemma block {q : ℕ} (hq : 40 ≤ q) (h : 1 / 100 ≤ D (4 * q - 1)) :
    0 ≤ D (4 * q) ∧ 0 ≤ D (4 * q + 1) ∧ 0 ≤ D (4 * q + 2) ∧ 1 / 100 ≤ D (4 * q + 3) := by
  have hq' : (40 : ℝ) ≤ q := by exact_mod_cast hq
  have u0 := U_four_le hq
  have u1 : U (4 * q + 1) ≤ 192 / 100 := by
    have := U_odd_le (show 80 ≤ 2 * q by omega)
    rwa [show 2 * (2 * q) + 1 = 4 * q + 1 by ring] at this
  have u2 := U_two q
  have u3 : U (4 * q + 3) ≤ 192 / 100 := by
    have := U_odd_le (show 80 ≤ 2 * q + 1 by omega)
    rwa [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring] at this
  have d0 := D_succ (4 * q - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ 4 * q by omega), Nat.cast_sub (show 1 ≤ 4 * q by omega)] at d0
  have d1 := D_succ (4 * q)
  have d2 := D_succ (4 * q + 1)
  have d3 := D_succ (4 * q + 2)
  simp only [add_assoc, Nat.reduceAdd] at d1 d2 d3
  push_cast at d0 d1 d2 d3
  rw [u2] at d2
  set K : ℝ := 4 * q + 1 with hK
  have hK' : 161 ≤ K := by linarith
  rw [show (4 * (q : ℝ) - 1 + 2) = K by ring] at d0
  rw [show (4 * (q : ℝ) + 2) = K + 1 by ring] at d1
  rw [show (4 * (q : ℝ) + 2 + 2) = K + 3 by ring] at d3
  have a0 : 87 / 100 / K ≤ (1 - U (4 * q)) / K := by gcongr; linarith
  have a1 : -(92 / 100) / (K + 1) ≤ (1 - U (4 * q + 1)) / (K + 1) := by gcongr; linarith
  have a3 : -(92 / 100) / (K + 3) ≤ (1 - U (4 * q + 3)) / (K + 3) := by gcongr; linarith
  have b0 : 87 / 100 / (K + 1) ≤ 87 / 100 / K := by gcongr; linarith
  have b1 : -(5 / 100) / (K + 1) = 87 / 100 / (K + 1) + -(92 / 100) / (K + 1) := by ring
  have b2 : 1 / (K + 3) ≤ (1 - 0) / (K + 2) := by rw [sub_zero]; gcongr; linarith
  have b3 : 8 / 100 / (K + 3) = 1 / (K + 3) + -(92 / 100) / (K + 3) := by ring
  have b4 : 5 / 100 / (K + 1) ≤ 8 / 100 / (K + 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have b5 : 5 / 100 / (K + 1) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have b6 : -(5 / 100) / (K + 1) = -(5 / 100 / (K + 1)) := neg_div _ _
  have b7 : 0 ≤ 87 / 100 / K := by positivity
  have b8 : 0 ≤ 1 / (K + 3) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma D_block (r : ℕ) : 1 / 100 ≤ D (4 * (40 + r) - 1) := by
  induction r with
  | zero =>
    have h1 := T_le (show 159 < 160 by norm_num)
    have h2 : (10000000 : ℝ) ≤ T 159 := by exact_mod_cast T_end
    have h3 : 4 * (40 + 0) - 1 = 159 := rfl
    rw [h3]
    linarith
  | succ r ih =>
    have := (block (by omega) ih).2.2.2
    rwa [show 4 * (40 + (r + 1)) - 1 = 4 * (40 + r) + 3 by omega]

lemma D_nonneg (n : ℕ) : 0 ≤ D n := by
  rcases lt_or_ge n 160 with hn | hn
  · have h1 : (0 : ℝ) ≤ T n := by exact_mod_cast T_nonneg n hn
    have := T_le hn
    have h2 : 0 ≤ (T n : ℝ) / 1000000000 := by positivity
    linarith
  · obtain ⟨r, s, hs, rfl⟩ : ∃ r s, s < 4 ∧ n = 4 * (40 + r) + s :=
      ⟨n / 4 - 40, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    obtain ⟨h0, h1, h2, h3⟩ := block (show 40 ≤ 40 + r by omega) (D_block r)
    interval_cases s
    · exact h0
    · exact h1
    · exact h2
    · linarith

theorem sum_U_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, U m / (m + 1) ≤ ∑ s ∈ Finset.range n, 1 / ((s : ℝ) + 2) := by
  have h : ∑ s ∈ Finset.range n, 1 / ((s : ℝ) + 2) - ∑ m ∈ Finset.Icc 1 n, U m / (m + 1) = D n := by
    induction n with
    | zero => simp [D]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), D_succ, ← ih]
      push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      ring
  linarith [D_nonneg n]

end Shepp.Signs
