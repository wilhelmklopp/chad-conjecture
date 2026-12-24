import Shepp.Signs.Basic
import Shepp.Ceiling.Main

/-!
# Nearly equal magnitudes: the increment is at most `U m`

If all magnitudes are close to `1`, the two events in `Fd` force the integers `tot e` and the moment of the
permuted signs into the ranges counted by `cntZero` and `cntOne`. For odd `m` one also counts the pairs
(last magnitude, signs of the others) for which the last kick can reverse the velocity.
-/

open Finset

namespace Shepp.Signs

variable {m : ℕ}

/-! ### Signs, sums and moments -/

lemma sz_cast (e : Bool) : ((sz e : ℤ) : ℝ) = sg e := by cases e <;> simp [sz, sg]

lemma abs_sg_eq (e : Bool) : |sg e| = 1 := by cases e <;> simp [sg]

lemma sz_not (e : Bool) : sz (!e) = -sz e := by cases e <;> simp [sz]

/-- The sum of the signs from the number of plus signs. -/
lemma tot_eq_true (e : Fin m → Bool) : tot e = 2 * (#{j | e j = true} : ℤ) - m := by
  have h : ∀ j, sz (e j) = 2 * (if e j = true then 1 else 0) - 1 := by
    intro j; cases e j <;> simp [sz]
  unfold tot
  rw [sum_congr rfl fun j _ => h j, sum_sub_distrib, ← mul_sum, card_filter]
  simp

/-- The sum of the signs from the number of minus signs. -/
lemma tot_eq_false (e : Fin m → Bool) : tot e = m - 2 * (#{j | e j = false} : ℤ) := by
  have h : ∀ j, sz (e j) = 1 - 2 * (if e j = false then 1 else 0) := by
    intro j; cases e j <;> simp [sz]
  unfold tot
  rw [sum_congr rfl fun j _ => h j, sum_sub_distrib, ← mul_sum, card_filter]
  simp

lemma tot_comp (σ : Equiv.Perm (Fin m)) (e : Fin m → Bool) : tot (e ∘ σ) = tot e :=
  Equiv.sum_comp σ (fun j => sz (e j))

lemma tot_not (e : Fin m → Bool) : tot (fun j => !e j) = -tot e := by
  unfold tot
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => sz_not _

/-- The moment if the sign `e j` stands at the place `σ j`. -/
def momP (σ : Equiv.Perm (Fin m)) (e : Fin m → Bool) : ℤ :=
  ∑ j, (2 * ((σ j : ℕ) : ℤ) + 1 - m) * sz (e j)

lemma momP_eq (σ : Equiv.Perm (Fin m)) (e : Fin m → Bool) : momP σ e = mom (e ∘ σ.symm) := by
  have h := Equiv.sum_comp σ (fun k : Fin m => (2 * ((k : ℕ) : ℤ) + 1 - m) * sz (e (σ.symm k)))
  simp only [Equiv.symm_apply_apply] at h
  exact h

lemma momP_not (σ : Equiv.Perm (Fin m)) (e : Fin m → Bool) : momP σ (fun j => !e j) = -momP σ e := by
  unfold momP
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [sz_not]; ring

/-- For a fixed order the signs can be renamed, so the order does not matter for the count. -/
lemma card_perm (Q : ℤ → ℤ → Prop) [∀ a b, Decidable (Q a b)] (σ : Equiv.Perm (Fin m)) :
    #{e : Fin m → Bool | Q (tot e) (momP σ e)} = #{e : Fin m → Bool | Q (tot e) (mom e)} := by
  refine Finset.card_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)) fun e => ?_
  have h : (Equiv.arrowCongr σ (Equiv.refl Bool)) e = e ∘ σ.symm := rfl
  simp only [mem_filter, mem_univ, true_and]
  rw [h, tot_comp, momP_eq]

/-! ### The probability of a small moment -/

/-- Probability over the order that the moment is at most `(m + 1) * |tot e|`. -/
noncomputable def th (e : Fin m → Bool) : ℝ :=
  avgPerm fun σ => if |momP σ e| ≤ (m + 1) * |tot e| then 1 else 0

lemma th_nonneg (e : Fin m → Bool) : 0 ≤ th e :=
  div_nonneg (sum_nonneg fun σ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

lemma th_comp (τ : Equiv.Perm (Fin m)) (e : Fin m → Bool) : th (e ∘ τ) = th e := by
  have h : ∀ σ, momP σ (e ∘ τ) = momP (σ * τ⁻¹) e := by
    intro σ
    rw [momP_eq, momP_eq]
    rfl
  unfold th avgPerm
  congr 1
  simp only [h, tot_comp]
  exact Equiv.sum_comp (Equiv.mulRight τ⁻¹)
    (fun σ => if |momP σ e| ≤ (m + 1) * |tot e| then (1 : ℝ) else 0)

lemma th_not (e : Fin m → Bool) : th (fun j => !e j) = th e := by
  unfold th
  simp only [momP_not, tot_not, abs_neg]

/-- Sign vectors with the same sum differ by a permutation of the places. -/
lemma exists_perm {e e' : Fin m → Bool} (h : tot e = tot e') : ∃ τ : Equiv.Perm (Fin m), e = e' ∘ τ := by
  have h1 : Fintype.card {j // e j = true} = Fintype.card {j // e' j = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rw [tot_eq_true, tot_eq_true] at h
    omega
  refine ⟨(Fintype.equivOfCardEq h1).extendSubtype, funext fun j => ?_⟩
  by_cases hj : e j = true
  · have := (Fintype.equivOfCardEq h1).extendSubtype_mem j hj
    rw [Function.comp_apply, hj, this]
  · have := (Fintype.equivOfCardEq h1).extendSubtype_not_mem j hj
    rw [Function.comp_apply, Bool.eq_false_iff.2 hj, Bool.eq_false_iff.2 this]

lemma th_congr {e e' : Fin m → Bool} (h : tot e = tot e') : th e = th e' := by
  obtain ⟨τ, rfl⟩ := exists_perm h
  exact th_comp τ e'

/-- The sum of `th` over the sign vectors with a given sum. -/
lemma sum_th (s : ℤ) : ∑ e : Fin m → Bool, (if tot e = s then th e else 0)
    = (#{e : Fin m → Bool | tot e = s ∧ |mom e| ≤ (m + 1) * |s|} : ℝ) := by
  have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h1 : ∀ e : Fin m → Bool, (if tot e = s then th e else 0)
      = (∑ σ : Equiv.Perm (Fin m), if tot e = s ∧ |momP σ e| ≤ (m + 1) * |s| then (1 : ℝ) else 0)
        / m.factorial := by
    intro e
    by_cases h : tot e = s
    · simp [h, th, avgPerm]
    · simp [h]
  rw [sum_congr rfl fun e _ => h1 e, ← sum_div, sum_comm, div_eq_iff hf]
  have h2 : ∀ σ : Equiv.Perm (Fin m), ∑ e : Fin m → Bool,
      (if tot e = s ∧ |momP σ e| ≤ (m + 1) * |s| then (1 : ℝ) else 0)
      = (#{e : Fin m → Bool | tot e = s ∧ |mom e| ≤ (m + 1) * |s|} : ℝ) := by
    intro σ
    rw [← card_perm (fun a b => a = s ∧ |b| ≤ (m + 1) * |s|) σ, card_filter]
    push_cast
    rfl
  rw [sum_congr rfl fun σ _ => h2 σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_comm]

/-- The number of sign vectors with sum `1`. -/
def cntSum (m : ℕ) : ℕ := #{e : Fin m → Bool | tot e = 1}

/-- For `|tot e| = 1` the probability does not depend on `e`. -/
lemma th_odd {e : Fin m → Bool} (h : |tot e| = 1) : th e = cntOne m / cntSum m := by
  obtain ⟨e₁, h1, h2⟩ : ∃ e₁ : Fin m → Bool, tot e₁ = 1 ∧ th e₁ = th e := by
    rcases (abs_eq (by norm_num)).1 h with h | h
    · exact ⟨e, h, rfl⟩
    · exact ⟨fun j => !e j, by rw [tot_not, h]; norm_num, th_not e⟩
  have h3 : (cntSum m : ℝ) ≠ 0 := by
    have : 0 < cntSum m := card_pos.2 ⟨e₁, by simp [h1]⟩
    exact_mod_cast this.ne'
  have h4 := sum_th (m := m) 1
  have h5 : ∀ e' : Fin m → Bool, (if tot e' = 1 then th e' else 0)
      = (if tot e' = 1 then (1 : ℝ) else 0) * th e := by
    intro e'
    by_cases h' : tot e' = 1
    · simp [h', ← h2, th_congr (h'.trans h1.symm)]
    · simp [h']
  rw [sum_congr rfl fun e' _ => h5 e', ← sum_mul] at h4
  have h6 : ∑ e' : Fin m → Bool, (if tot e' = 1 then (1 : ℝ) else 0) = cntSum m := by
    rw [cntSum, card_filter]
    push_cast
    rfl
  rw [h6] at h4
  rw [eq_div_iff h3, mul_comm, h4, cntOne]
  simp

/-! ### What the events force -/

/-- Changing the weights `1` slightly changes a sum slightly. -/
lemma abs_sum_sub_le {o c : Fin m → ℝ} {η C : ℝ} (hη : 0 ≤ η) (ho : ∀ j, |o j - 1| ≤ η)
    (hc : ∀ j, |c j| ≤ C) : |∑ j, o j * c j - ∑ j, c j| ≤ m * (η * C) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |o j * c j - c j| ≤ ∑ _j : Fin m, η * C := sum_le_sum fun j _ => by
        rw [show o j * c j - c j = (o j - 1) * c j by ring, abs_mul]
        exact mul_le_mul (ho j) (hc j) (abs_nonneg _) hη
    _ = m * (η * C) := by simp

/-- Both events together: the sum is `-1`, `0` or `1`, and the moment is at most `(m + 1) * |tot e|`. -/
lemma event {b : Fin (m + 1) → ℝ} {η : ℝ} (hη : 0 ≤ η) (hη' : η * ((m : ℝ) + 1) ^ 2 ≤ 1 / 4)
    (hb : ∀ j, |b j - 1| < η) (i : Fin (m + 1)) (e : Fin m → Bool)
    (h : |lin (others b i) fun j => sg (e j)| < b i) :
    |tot e| ≤ 1 ∧ ∀ σ : Equiv.Perm (Fin m),
      |lin (fun j => others b i j * sg (e j)) (wt σ)| < |∑ j, others b i j * sg (e j)| →
      |momP σ e| ≤ (m + 1) * |tot e| := by
  have hx : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have ho : ∀ j, |others b i j - 1| ≤ η := fun j => (hb _).le
  have h1 := abs_sum_sub_le hη ho (c := fun j => sg (e j)) (C := 1) fun j => (abs_sg_eq _).le
  have hS : ∑ j, sg (e j) = (tot e : ℝ) := by
    unfold tot
    push_cast
    exact sum_congr rfl fun j _ => (sz_cast _).symm
  unfold lin at h
  rw [hS] at h1
  set T := ∑ j, others b i j * sg (e j)
  have h2 : |(tot e : ℝ)| ≤ |T| + m * (η * 1) := by
    have := abs_sub_abs_le_abs_sub (tot e : ℝ) T
    rw [abs_sub_comm] at this
    linarith
  have h2' : |T| ≤ |(tot e : ℝ)| + m * (η * 1) := by
    have := abs_sub_abs_le_abs_sub T (tot e : ℝ)
    linarith
  have h3 := (abs_lt.1 (hb i)).2
  have p1 : 0 ≤ η * m := mul_nonneg hη hx
  have p2 : 0 ≤ η * m * m := mul_nonneg p1 hx
  constructor
  · have : |(tot e : ℝ)| < 2 := by nlinarith
    have h4 : |tot e| < 2 := by exact_mod_cast this
    omega
  · intro σ hσ
    have h5 := abs_sum_sub_le hη ho (c := fun j => (2 * ((σ j : ℕ) : ℝ) + 1 - m) * sg (e j)) (C := m)
      fun j => by
        rw [abs_mul, abs_sg_eq, mul_one, abs_le]
        have : ((σ j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (σ j).isLt
        have : (0 : ℝ) ≤ ((σ j : ℕ) : ℝ) := Nat.cast_nonneg _
        constructor <;> linarith
    have hM : ∑ j, (2 * ((σ j : ℕ) : ℝ) + 1 - m) * sg (e j) = (momP σ e : ℝ) := by
      unfold momP
      push_cast
      exact sum_congr rfl fun j _ => by rw [sz_cast]
    have hW : ∑ j, others b i j * ((2 * ((σ j : ℕ) : ℝ) + 1 - m) * sg (e j))
        = (m + 1) * lin (fun j => others b i j * sg (e j)) (wt σ) := by
      unfold lin wt
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hM, hW] at h5
    set L := lin (fun j => others b i j * sg (e j)) (wt σ)
    have h6 := abs_sub_abs_le_abs_sub (momP σ e : ℝ) ((m + 1) * L)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m + 1)] at h6
    have h7 : ((m : ℝ) + 1) * |L| ≤ (m + 1) * (|(tot e : ℝ)| + m * (η * 1)) :=
      mul_le_mul_of_nonneg_left (hσ.le.trans h2') (by positivity)
    have h8 : |(momP σ e : ℝ)| < (m + 1) * |(tot e : ℝ)| + 1 := by nlinarith
    have h9 : |momP σ e| < (m + 1) * |tot e| + 1 := by exact_mod_cast h8
    omega

/-- `Fd` in terms of `th`. -/
lemma Fd_le_sum {b : Fin (m + 1) → ℝ} {η : ℝ} (hη : 0 ≤ η) (hη' : η * ((m : ℝ) + 1) ^ 2 ≤ 1 / 4)
    (hb : ∀ j, |b j - 1| < η) :
    Fd b ≤ (∑ i, ∑ e : Fin m → Bool,
      if (|lin (others b i) fun j => sg (e j)| < b i) ∧ |tot e| ≤ 1 then th e else 0) / 2 ^ m := by
  unfold Fd avgSign
  rw [← sum_div]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun e _ => ?_) (by positivity)
  beta_reduce
  by_cases h : |lin (others b i) fun j => sg (e j)| < b i
  · obtain ⟨h1, h2⟩ := event hη hη' hb i e h
    rw [ite_eq_left h, ite_eq_left ⟨h, h1⟩]
    unfold PD th avgPerm
    refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (Nat.cast_nonneg _)
    by_cases h3 : |lin (fun j => others b i j * sg (e j)) (wt σ)| < |∑ j, others b i j * sg (e j)|
    · rw [ite_eq_left h3, ite_eq_left (h2 σ h3)]
    · rw [ite_eq_right h3]
      split_ifs <;> norm_num
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]

/-! ### Counting the pairs for odd length -/

lemma tot_succAbove (i : Fin (m + 1)) (f : Fin (m + 1) → Bool) :
    tot f = sz (f i) + tot fun j => f (i.succAbove j) := Fin.sum_univ_succAbove _ i

lemma lin_succAbove (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (f : Fin (m + 1) → Bool) :
    (lin b fun j => sg (f j)) = b i * sg (f i) + lin (others b i) fun j => sg (f (i.succAbove j)) :=
  Fin.sum_univ_succAbove _ i

/-- Give the `i`-th place the sign `-tot e`: the sum becomes `0`, and this sign is the sign of the new
linear form. -/
lemma card_pair_le (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    #{e : Fin m → Bool | (|lin (others b i) fun j => sg (e j)| < b i) ∧ |tot e| = 1}
      ≤ #{f : Fin (m + 1) → Bool | tot f = 0 ∧ 0 < sg (f i) * lin b fun j => sg (f j)} := by
  refine card_le_card_of_injOn (fun e => i.insertNth (decide (tot e = -1)) e) ?_ ?_
  · intro e he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
    obtain ⟨h1, h2⟩ := he
    rw [tot_succAbove i, lin_succAbove b i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have h3 := abs_lt.1 h1
    rcases (abs_eq (by norm_num)).1 h2 with h | h
    · have hd : decide (tot e = -1) = false := by rw [h]; decide
      rw [hd]
      refine ⟨by rw [h]; simp [sz], ?_⟩
      simp only [sg, Bool.false_eq_true, ite_false] at h3 ⊢
      linarith [h3.2]
    · have hd : decide (tot e = -1) = true := by rw [h]; decide
      rw [hd]
      refine ⟨by rw [h]; simp [sz], ?_⟩
      simp only [sg, ite_true] at h3 ⊢
      linarith [h3.1]
  · intro e _ e' _ h
    funext j
    have := congrFun h (i.succAbove j)
    simpa using this

/-- If the sum is `0`, at most as many places carry the sign of `V` as carry a minus sign. -/
lemma card_side_le (f : Fin (m + 1) → Bool) (hf : tot f = 0) (V : ℝ) :
    #{i | 0 < sg (f i) * V} ≤ #{i | f i = false} := by
  have h1 := tot_eq_true f
  have h2 := tot_eq_false f
  rcases le_or_gt V 0 with hV | hV
  · refine card_le_card fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    by_contra h
    rw [Bool.not_eq_false] at h
    rw [h] at hi
    simp only [sg, ite_true] at hi
    linarith
  · have h3 : #{i | 0 < sg (f i) * V} ≤ #{i | f i = true} := by
      refine card_le_card fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_contra h
      rw [Bool.not_eq_true] at h
      rw [h] at hi
      simp only [sg, Bool.false_eq_true, ite_false] at hi
      linarith
    omega

lemma card_minus_le (i : Fin (m + 1)) :
    #{f : Fin (m + 1) → Bool | tot f = 0 ∧ f i = false} ≤ cntSum m := by
  refine card_le_card_of_injOn (fun f j => f (i.succAbove j)) ?_ ?_
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    have := tot_succAbove i f
    rw [hf.1, hf.2] at this
    simp only [sz, Bool.false_eq_true, ite_false] at this
    omega
  · intro f hf g hg h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf hg
    funext k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · rw [hf.2, hg.2]
    · exact congrFun h j

/-- The number of pairs (last magnitude, signs of the others) with a possible reversal. -/
lemma pairs_le (b : Fin (m + 1) → ℝ) :
    ∑ i, #{e : Fin m → Bool | (|lin (others b i) fun j => sg (e j)| < b i) ∧ |tot e| = 1}
      ≤ (m + 1) * cntSum m := by
  calc _ ≤ ∑ i, #{f : Fin (m + 1) → Bool | tot f = 0 ∧ 0 < sg (f i) * lin b fun j => sg (f j)} :=
        sum_le_sum fun i _ => card_pair_le b i
    _ ≤ ∑ i, #{f : Fin (m + 1) → Bool | tot f = 0 ∧ f i = false} := by
        simp only [card_filter]
        rw [sum_comm, sum_comm (s := (univ : Finset (Fin (m + 1))))]
        refine sum_le_sum fun f _ => ?_
        by_cases hf : tot f = 0
        · simp only [hf, true_and]
          rw [← card_filter, ← card_filter]
          exact card_side_le f hf _
        · simp [hf]
    _ ≤ ∑ _i : Fin (m + 1), cntSum m := sum_le_sum fun i _ => card_minus_le i
    _ = (m + 1) * cntSum m := by simp

/-! ### The two theorems -/

lemma eta_le {K : ℕ} (hK : m + 1 ≤ K) : 1 / (4 * (K : ℝ) ^ 2) * ((m : ℝ) + 1) ^ 2 ≤ 1 / 4 := by
  have h1 : (m : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have h0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : ((m : ℝ) + 1) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ h0.le h1 2
  have h3 : (0 : ℝ) < (K : ℝ) ^ 2 := lt_of_lt_of_le (by positivity) h2
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- For nearly equal magnitudes the increment is at most `U m`. -/
theorem Fd_le_U {m K : ℕ} (hm : 1 ≤ m) (hK : m + 1 ≤ K) {b : Fin (m + 1) → ℝ} (hb : Generic b)
    (hnear : ∀ j, |b j - 1| < 1 / (4 * (K : ℝ) ^ 2)) : Fd b ≤ U m := by
  have _ := hm
  have _ := hb
  refine (Fd_le_sum (by positivity) (eta_le hK) hnear).trans ?_
  unfold U
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases hp : Even m
  · rw [ite_eq_left hp]
    have h1 : ∀ i : Fin (m + 1), (∑ e : Fin m → Bool,
        if (|lin (others b i) fun j => sg (e j)| < b i) ∧ |tot e| ≤ 1 then th e else 0)
        ≤ cntZero m := by
      intro i
      have h2 := sum_th (m := m) 0
      have h3 : #{e : Fin m → Bool | tot e = 0 ∧ |mom e| ≤ (m + 1) * |(0 : ℤ)|} = cntZero m := by
        simp [cntZero]
      rw [h3] at h2
      rw [← h2]
      refine sum_le_sum fun e _ => ?_
      by_cases h : (|lin (others b i) fun j => sg (e j)| < b i) ∧ |tot e| ≤ 1
      · have h4 : tot e = 0 := by
          have h5 := abs_le.1 h.2
          have h6 := tot_eq_true e
          obtain ⟨r, hr⟩ := hp
          omega
        rw [ite_eq_left h, ite_eq_left h4]
      · rw [ite_eq_right h]
        split_ifs
        exacts [th_nonneg e, le_rfl]
    refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
    simp
  · rw [ite_eq_right hp]
    set t : ℝ := cntOne m / cntSum m with ht
    have ht0 : 0 ≤ t := by positivity
    have h1 : ∀ i : Fin (m + 1), (∑ e : Fin m → Bool,
        if (|lin (others b i) fun j => sg (e j)| < b i) ∧ |tot e| ≤ 1 then th e else 0)
        = (#{e : Fin m → Bool | (|lin (others b i) fun j => sg (e j)| < b i) ∧ |tot e| = 1} : ℝ)
          * t := by
      intro i
      rw [card_filter]
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun e _ => ?_
      have h2 : |tot e| ≤ 1 ↔ |tot e| = 1 := by
        refine ⟨fun h => ?_, fun h => h.le⟩
        have h6 := tot_eq_true e
        have h7 : tot e ≠ 0 := fun h0 => hp ⟨#{j | e j = true}, by omega⟩
        have h8 := abs_pos.2 h7
        omega
      simp only [h2]
      by_cases h : (|lin (others b i) fun j => sg (e j)| < b i) ∧ |tot e| = 1
      · rw [ite_eq_left h, ite_eq_left h, one_mul, th_odd h.2]
      · rw [ite_eq_right h, ite_eq_right h, zero_mul]
    rw [sum_congr rfl fun i _ => h1 i, ← sum_mul]
    have h3 : (∑ i, (#{e : Fin m → Bool |
        (|lin (others b i) fun j => sg (e j)| < b i) ∧ |tot e| = 1} : ℝ)) ≤ (m + 1) * cntSum m := by
      exact_mod_cast pairs_le b
    refine (mul_le_mul_of_nonneg_right h3 ht0).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases h0 : (cntSum m : ℝ) = 0
    · rw [h0, zero_mul]
      exact Nat.cast_nonneg _
    · rw [ht, mul_div_cancel₀ _ h0]

/-- The mean number of passages for nearly equal magnitudes. -/
theorem meanPass_near {n K : ℕ} (hK : n + 1 ≤ K) {b : Fin (n + 1) → ℝ} (hb : Generic b)
    (hnear : ∀ j, |b j - 1| < 1 / (4 * (K : ℝ) ^ 2)) :
    2 * meanPass b ≤ ∑ m ∈ Finset.Icc 1 n, U m / (m + 1) := by
  induction n with
  | zero => simp [meanPass_one]
  | succ n ih =>
    have h1 := meanPass_succ (by omega : 1 ≤ n + 1) b hb
    have h2 := Fd_le_U (by omega : 1 ≤ n + 1) hK hb hnear
    have h3 : ∑ i, 2 * meanPass (others b i) ≤ ∑ _i : Fin (n + 1 + 1),
        ∑ m ∈ Finset.Icc 1 n, U m / ((m : ℝ) + 1) :=
      sum_le_sum fun i _ => ih (by omega) (generic_others hb i) fun j => hnear _
    rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    rw [sum_Icc_succ_top (by omega), h1]
    set Q := ∑ i, meanPass (others b i)
    set R := ∑ m ∈ Finset.Icc 1 n, U m / ((m : ℝ) + 1)
    have hk : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have h4 : 2 * Q / (((n + 1 : ℕ) : ℝ) + 1) ≤ R := by
      rw [div_le_iff₀ hk, mul_comm R]
      exact_mod_cast h3
    have h5 := div_le_div_of_nonneg_right h2 hk.le
    calc 2 * (Q / (((n + 1 : ℕ) : ℝ) + 1) + Fd b / (2 * (((n + 1 : ℕ) : ℝ) + 1)))
        = 2 * Q / (((n + 1 : ℕ) : ℝ) + 1) + Fd b / (((n + 1 : ℕ) : ℝ) + 1) := by
          field_simp
      _ ≤ _ := add_le_add h4 h5

end Shepp.Signs

