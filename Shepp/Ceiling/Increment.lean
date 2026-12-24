import Shepp.Ceiling.Basic

/-! # The increment of the mean number of passages -/

open MeasureTheory Finset
namespace Shepp

variable {m N : ℕ}

namespace Increment

/-! ### Splitting off the last kick -/

/-- The permutation sending the last place to `p.1` and the other places by `p.2` to the rest. -/
def permOf (p : Fin (m + 1) × Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  (finSuccEquivLast.trans (Equiv.optionCongr p.2)).trans (finSuccEquiv' p.1).symm

lemma permOf_last (p : Fin (m + 1) × Equiv.Perm (Fin m)) : permOf p (Fin.last m) = p.1 := by
  simp [permOf]

lemma permOf_castSucc (p : Fin (m + 1) × Equiv.Perm (Fin m)) (j : Fin m) :
    permOf p j.castSucc = p.1.succAbove (p.2 j) := by
  simp [permOf]

lemma permOf_bijective : Function.Bijective (permOf (m := m)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨i, σ⟩ ⟨i', σ'⟩ h
    have h1 : i = i' := by
      have := congrArg (fun π => π (Fin.last m)) h
      simpa only [permOf_last] using this
    subst h1
    have h2 : σ = σ' := by
      ext1 j
      have := congrArg (fun π => π j.castSucc) h
      simp only [permOf_castSucc] at this
      exact Fin.succAbove_right_injective this
    rw [h2]
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- Sum over orders and signs, split by the last kick. -/
lemma sum_split (b : Fin (m + 1) → ℝ) (F : (Fin m → ℝ) → ℝ → ℝ) :
    ∑ π : Equiv.Perm (Fin (m + 1)), ∑ e : Fin (m + 1) → Bool,
      F (fun j => sg (e j.castSucc) * b (π j.castSucc)) (sg (e (Fin.last m)) * b (π (Fin.last m)))
    = ∑ i, ∑ σ : Equiv.Perm (Fin m), ∑ e : Fin m → Bool, ∑ ε : Bool,
      F (fun j => sg (e j) * others b i (σ j)) (sg ε * b i) := by
  rw [← permOf_bijective.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ε _ => ?_
  simp only [permOf_last, permOf_castSucc, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last,
    others]

/-! ### One more kick -/

lemma passages_cast (v : Fin N → ℝ) : (passages v : ℝ) =
    ∑ k ∈ range N, (if pos v k * pos v (k + 1) < 0 then (1 : ℝ) else 0)
      + if pos v N * ∑ j, v j < 0 then 1 else 0 := by
  unfold passages
  rw [Nat.cast_add, Finset.card_filter, Nat.cast_sum]
  push_cast
  congr

lemma pos_init (w : Fin (m + 1) → ℝ) {k : ℕ} (hk : k ≤ m) :
    pos w k = pos (fun j => w j.castSucc) k := by
  unfold pos
  rw [Fin.sum_univ_castSucc]
  simp [Nat.sub_eq_zero_of_le hk]

lemma pos_succ_last (w : Fin (m + 1) → ℝ) :
    pos w (m + 1) = pos (fun j => w j.castSucc) m + (∑ j : Fin m, w j.castSucc + w (Fin.last m)) := by
  unfold pos
  rw [Fin.sum_univ_castSucc, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have : m + 1 - (j.castSucc : ℕ) = (m - (j : ℕ)) + 1 := by
      have := j.isLt
      simp only [Fin.val_castSucc]
      omega
    rw [this]
    push_cast
    ring
  · simp

/-- A line starting at `X` with velocity `S` crosses `0` either before or after time one. -/
lemma line_cross {X S : ℝ} (h : X + S ≠ 0) :
    (if X * (X + S) < 0 then (1 : ℝ) else 0) + (if (X + S) * S < 0 then 1 else 0)
      = if X * S < 0 then 1 else 0 := by
  rcases lt_or_ge (X * S) 0 with h0 | h0
  · rw [ite_eq_left h0]
    rcases mul_neg_iff.1 h0 with ⟨hX, hS⟩ | ⟨hX, hS⟩ <;> rcases lt_or_gt_of_ne h with h1 | h1
    · rw [ite_eq_left (mul_neg_of_pos_of_neg hX h1), ite_eq_right (mul_pos_of_neg_of_neg h1 hS).not_gt, add_zero]
    · rw [ite_eq_right (mul_pos hX h1).not_gt, ite_eq_left (mul_neg_of_pos_of_neg h1 hS), zero_add]
    · rw [ite_eq_right (mul_pos_of_neg_of_neg hX h1).not_gt, ite_eq_left (mul_neg_of_neg_of_pos h1 hS), zero_add]
    · rw [ite_eq_left (mul_neg_of_neg_of_pos hX h1), ite_eq_right (mul_pos h1 hS).not_gt, add_zero]
  · rw [ite_eq_right h0.not_gt, ite_eq_right (by nlinarith [sq_nonneg X]), ite_eq_right (by nlinarith [sq_nonneg S]),
      add_zero]

/-- The change in the number of passages caused by the last kick. -/
lemma passages_last (w : Fin (m + 1) → ℝ)
    (h : pos (fun j => w j.castSucc) m + (∑ j : Fin m, w j.castSucc + w (Fin.last m)) ≠ 0) :
    (passages w : ℝ) = passages (fun j => w j.castSucc)
      + ((if pos (fun j => w j.castSucc) m * (∑ j : Fin m, w j.castSucc + w (Fin.last m)) < 0
          then 1 else 0)
        - if pos (fun j => w j.castSucc) m * ∑ j : Fin m, w j.castSucc < 0 then 1 else 0) := by
  rw [passages_cast, passages_cast, Finset.sum_range_succ, pos_succ_last, pos_init w le_rfl,
    Fin.sum_univ_castSucc, ← line_cross h]
  have : ∑ k ∈ range m, (if pos w k * pos w (k + 1) < 0 then (1 : ℝ) else 0)
      = ∑ k ∈ range m, (if pos (fun j => w j.castSucc) k * pos (fun j => w j.castSucc) (k + 1) < 0
          then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [pos_init w hk.le, pos_init w (Nat.succ_le_of_lt hk)]
  rw [this]
  ring

/-- Sum over the sign of the last kick. -/
lemma sum_sign {X V b : ℝ} (hb : 0 < b) (hX : X ≠ 0) (h1 : V + b ≠ 0) (h2 : V - b ≠ 0) :
    ∑ ε : Bool, ((if X * (V + sg ε * b) < 0 then (1 : ℝ) else 0) - if X * V < 0 then 1 else 0)
      = if |V| < b then 1 - 2 * (if X * V < 0 then 1 else 0) else 0 := by
  have key : ∀ Y : ℝ, (if X * Y < 0 then (1 : ℝ) else 0) =
      if 0 < X then (if Y < 0 then 1 else 0) else (if 0 < Y then 1 else 0) := by
    intro Y
    rcases lt_or_gt_of_ne hX with h | h
    · simp only [mul_neg_iff, h, h.not_gt, false_and, true_and, false_or, ite_false]
    · simp only [mul_neg_iff, h, h.not_gt, false_and, true_and, or_false, ite_true]
  rw [Fintype.sum_bool]
  simp only [sg, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul, ← sub_eq_add_neg]
  rw [key, key, key]
  by_cases hV : |V| < b
  · rw [ite_eq_left hV]
    have h3 := abs_lt.1 hV
    have h4 : 0 < V + b := by linarith
    have h5 : V - b < 0 := by linarith
    simp only [h4, h5, h4.not_gt, h5.not_gt, ite_true, ite_false]
    split_ifs <;> norm_num
  · rw [ite_eq_right hV]
    rcases le_abs.1 (not_lt.1 hV) with h | h
    · have h4 : 0 < V + b := by linarith
      have h5 : 0 < V - b := lt_of_le_of_ne (by linarith) (Ne.symm h2)
      have h6 : 0 < V := by linarith
      simp only [h4, h5, h6, h4.not_gt, h5.not_gt, h6.not_gt, ite_true, ite_false]
      split_ifs <;> norm_num
    · have h4 : V + b < 0 := lt_of_le_of_ne (by linarith) h1
      have h5 : V - b < 0 := by linarith
      have h6 : V < 0 := by linarith
      simp only [h4, h5, h6, h4.not_gt, h5.not_gt, h6.not_gt, ite_true, ite_false]
      split_ifs <;> norm_num

/-! ### Averaging over the order of the first kicks -/

/-- Position when the last kick comes, if the kick `v j` comes at time `σ j`. -/
def place (v : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : ℝ :=
  ∑ j, v j * ((m - (σ j : ℕ) : ℕ) : ℝ)

/-- Position and velocity for the reversed order. -/
lemma place_rev (v : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    place v (σ.trans Fin.revPerm) = (m + 1) * ∑ j, v j - place v σ := by
  unfold place
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := (σ j).isLt
  have h1 : m - ((σ.trans Fin.revPerm) j : ℕ) = (σ j : ℕ) + 1 := by
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [h1, Nat.cast_sub hj.le]
  push_cast
  ring

/-- The centred linear form in terms of the position. -/
lemma lin_wt (v : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    (m + 1) * lin v (wt σ) = (m + 1) * ∑ j, v j - 2 * place v σ := by
  unfold place lin wt
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_sub (σ j).isLt.le]
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `X` is strictly between `0` and `K * V` iff neither `X` nor `K * V - X` is opposite to `V`. -/
lemma between {X V K L : ℝ} (hK : 0 < K) (hV : V ≠ 0) (hX : X ≠ 0) (hX' : K * V - X ≠ 0)
    (hL : K * L = K * V - 2 * X) :
    (1 - 2 * (if X * V < 0 then (1 : ℝ) else 0)) + (1 - 2 * (if (K * V - X) * V < 0 then 1 else 0))
      = 2 * if |L| < |V| then 1 else 0 := by
  have hV2 : 0 < V * V := mul_self_pos.2 hV
  have e : |L| < |V| ↔ 0 < (X * V) * ((K * V - X) * V) := by
    rw [← sq_lt_sq]
    have h1 : K ^ 2 * (V ^ 2 - L ^ 2) = 4 * (X * (K * V - X)) := by
      have : K ^ 2 * L ^ 2 = (K * V - 2 * X) ^ 2 := by rw [← hL]; ring
      nlinarith
    have h2 : (X * V) * ((K * V - X) * V) = (V * V) * (X * (K * V - X)) := by ring
    rw [h2, mul_pos_iff_of_pos_left hV2, ← sub_pos, ← mul_pos_iff_of_pos_left (pow_pos hK 2), h1]
    constructor <;> intro h <;> linarith
  have hs : 0 < X * V + (K * V - X) * V := by nlinarith
  have hp : X * V ≠ 0 := mul_ne_zero hX hV
  have hq : (K * V - X) * V ≠ 0 := mul_ne_zero hX' hV
  simp only [e]
  generalize X * V = p at *
  generalize (K * V - X) * V = q at *
  rcases lt_or_gt_of_ne hp with h | h <;> rcases lt_or_gt_of_ne hq with h' | h'
  · linarith
  · rw [ite_eq_left h, ite_eq_right h'.not_gt, ite_eq_right (mul_neg_of_neg_of_pos h h').not_gt]; norm_num
  · rw [ite_eq_right h.not_gt, ite_eq_left h', ite_eq_right (mul_neg_of_pos_of_neg h h').not_gt]; norm_num
  · rw [ite_eq_right h.not_gt, ite_eq_right h'.not_gt, ite_eq_left (mul_pos h h')]; norm_num

/-- Sum over the order of the first kicks. -/
lemma sum_order (v : Fin m → ℝ) (hV : ∑ j, v j ≠ 0) (hX : ∀ σ, place v σ ≠ 0) :
    ∑ σ : Equiv.Perm (Fin m), (1 - 2 * (if place v σ * ∑ j, v j < 0 then (1 : ℝ) else 0))
      = m.factorial * PD v := by
  have h1 : ∑ σ : Equiv.Perm (Fin m), (1 - 2 * (if place v σ * ∑ j, v j < 0 then (1 : ℝ) else 0))
      = ∑ σ : Equiv.Perm (Fin m), (1 - 2 * (if ((m + 1) * ∑ j, v j - place v σ) * ∑ j, v j < 0
          then (1 : ℝ) else 0)) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft (Fin.revPerm : Equiv.Perm (Fin m)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← place_rev]
    rfl
  have h2 : (m.factorial : ℝ) * PD v
      = ∑ σ : Equiv.Perm (Fin m), if |lin v (wt σ)| < |∑ j, v j| then (1 : ℝ) else 0 := by
    unfold PD avgPerm
    rw [mul_div_cancel₀ _ (by exact_mod_cast m.factorial_ne_zero)]
  have h3 : ∑ σ : Equiv.Perm (Fin m), (1 - 2 * (if place v σ * ∑ j, v j < 0 then (1 : ℝ) else 0))
      + ∑ σ : Equiv.Perm (Fin m), (1 - 2 * (if ((m + 1) * ∑ j, v j - place v σ) * ∑ j, v j < 0
          then (1 : ℝ) else 0)) = 2 * (m.factorial * PD v) := by
    rw [h2, ← Finset.sum_add_distrib, Finset.mul_sum (univ : Finset (Equiv.Perm (Fin m)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine between (by positivity) hV (hX σ) ?_ (lin_wt v σ)
    rw [← place_rev]
    exact hX _
  linarith

/-! ### Genericity -/

/-- The sign as an integer. -/
def sgZ (e : Bool) : ℤ := if e then 1 else -1

lemma sgZ_cast (e : Bool) : ((sgZ e : ℤ) : ℝ) = sg e := by cases e <;> simp [sgZ, sg]

lemma sgZ_ne (e : Bool) : sgZ e ≠ 0 := by cases e <;> simp [sgZ]

lemma gen_ne {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1)) (c₀ : ℤ) (c : Fin m → ℤ)
    (h : c₀ ≠ 0 ∨ ∃ j, c j ≠ 0) : c₀ * b i + ∑ j, (c j : ℝ) * others b i j ≠ 0 := by
  have h1 := hb.2 (i.insertNth c₀ c) (by
    intro h0
    rcases h with h | ⟨j, h⟩
    · apply h
      have := congrFun h0 i
      simpa using this
    · apply h
      have := congrFun h0 (i.succAbove j)
      simpa using this)
  rw [Fin.sum_univ_succAbove _ i] at h1
  simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, others] using h1

/-! ### The contribution of one last magnitude -/

lemma pos_comp (v : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    pos (fun j => v (σ j)) m = place v σ⁻¹ := by
  unfold pos place
  rw [← Equiv.sum_comp σ (fun j => v j * ((m - (σ⁻¹ j : ℕ) : ℕ) : ℝ))]
  simp

/-- All the facts about signed generic magnitudes that are used. -/
lemma gen_facts (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1))
    (e : Fin m → Bool) :
    (∑ j, others b i j * sg (e j) ≠ 0) ∧
    (∑ j, others b i j * sg (e j) + b i ≠ 0) ∧ (∑ j, others b i j * sg (e j) - b i ≠ 0) ∧
    (∀ σ, place (fun j => others b i j * sg (e j)) σ ≠ 0) ∧
    (∀ σ ε, place (fun j => others b i j * sg (e j)) σ
      + (∑ j, others b i j * sg (e j) + sg ε * b i) ≠ 0) := by
  have j₀ : Fin m := ⟨0, hm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := gen_ne hb i 0 (fun j => sgZ (e j)) (Or.inr ⟨j₀, sgZ_ne _⟩)
    simpa [sgZ_cast, mul_comm] using this
  · have := gen_ne hb i 1 (fun j => sgZ (e j)) (Or.inl one_ne_zero)
    simpa [sgZ_cast, mul_comm, add_comm] using this
  · have := gen_ne hb i (-1) (fun j => sgZ (e j)) (Or.inl (by norm_num))
    intro h
    apply this
    simp only [sgZ_cast]
    push_cast
    rw [← h, sub_eq_neg_add, neg_one_mul]
    simp only [mul_comm]
  · intro σ
    have := gen_ne hb i 0 (fun j => sgZ (e j) * ((m - (σ j : ℕ) : ℕ) : ℤ)) (Or.inr ⟨j₀, by
      refine mul_ne_zero (sgZ_ne _) ?_
      have := (σ j₀).isLt
      omega⟩)
    intro h
    apply this
    rw [← h]
    unfold place
    push_cast
    simp only [sgZ_cast, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro σ ε
    have := gen_ne hb i (sgZ ε) (fun j => sgZ (e j) * ((m - (σ j : ℕ) : ℕ) : ℤ) + sgZ (e j))
      (Or.inl (sgZ_ne _))
    intro h
    apply this
    rw [← h]
    unfold place
    push_cast
    simp only [sgZ_cast]
    rw [← add_assoc, ← Finset.sum_add_distrib, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Signs may be attached to the magnitudes instead of the places. -/
lemma sum_signs_comp (o : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (H : (Fin m → ℝ) → ℝ) :
    ∑ e : Fin m → Bool, H (fun j => sg (e j) * o (σ j))
      = ∑ e : Fin m → Bool, H (fun j => (fun l => o l * sg (e l)) (σ j)) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)) _ _ fun e => ?_
  congr 1
  funext j
  simp [Equiv.arrowCongr, mul_comm]

/-- The contribution of the last magnitude `b i`. -/
lemma sum_last (hm : 1 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1)) :
    ∑ σ : Equiv.Perm (Fin m), ∑ e : Fin m → Bool, ∑ ε : Bool,
      ((if pos (fun j => sg (e j) * others b i (σ j)) m
            * (∑ j, sg (e j) * others b i (σ j) + sg ε * b i) < 0 then (1 : ℝ) else 0)
        - if pos (fun j => sg (e j) * others b i (σ j)) m
            * ∑ j, sg (e j) * others b i (σ j) < 0 then 1 else 0)
    = m.factorial * (2 ^ m * avgSign fun e =>
        if |lin (others b i) e| < b i then PD (fun j => others b i j * e j) else 0) := by
  have h1 : ∀ σ : Equiv.Perm (Fin m), ∑ e : Fin m → Bool, ∑ ε : Bool,
      ((if pos (fun j => sg (e j) * others b i (σ j)) m
            * (∑ j, sg (e j) * others b i (σ j) + sg ε * b i) < 0 then (1 : ℝ) else 0)
        - if pos (fun j => sg (e j) * others b i (σ j)) m
            * ∑ j, sg (e j) * others b i (σ j) < 0 then 1 else 0)
      = ∑ e : Fin m → Bool, if |∑ j, others b i j * sg (e j)| < b i then
          1 - 2 * (if place (fun j => others b i j * sg (e j)) σ⁻¹
            * ∑ j, others b i j * sg (e j) < 0 then (1 : ℝ) else 0) else 0 := by
    intro σ
    rw [sum_signs_comp (others b i) σ (fun v => ∑ ε : Bool,
      ((if pos v m * (∑ j, v j + sg ε * b i) < 0 then (1 : ℝ) else 0)
        - if pos v m * ∑ j, v j < 0 then 1 else 0))]
    refine Finset.sum_congr rfl fun e _ => ?_
    obtain ⟨-, h2, h3, h4, -⟩ := gen_facts hm hb i e
    rw [pos_comp (fun l => others b i l * sg (e l)) σ,
      Equiv.sum_comp σ (fun l => others b i l * sg (e l))]
    exact sum_sign (hb.1 i) (h4 _) h2 h3
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
  unfold avgSign
  rw [mul_div_cancel₀ _ (by positivity), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨h2, -, -, h4, -⟩ := gen_facts hm hb i e
  unfold lin
  by_cases h : |∑ j, others b i j * sg (e j)| < b i
  · simp only [ite_eq_left h]
    rw [← sum_order _ h2 h4]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) (fun σ =>
      1 - 2 * (if place (fun j => others b i j * sg (e j)) σ
            * ∑ j, others b i j * sg (e j) < 0 then (1 : ℝ) else 0))
  · simp only [ite_eq_right h]
    simp

/-- `meanPass` as a plain sum. -/
lemma meanPass_eq (b : Fin N → ℝ) : (N.factorial * 2 ^ N : ℝ) * meanPass b =
    ∑ π : Equiv.Perm (Fin N), ∑ e : Fin N → Bool, (passages fun j => sg (e j) * b (π j) : ℝ) := by
  unfold meanPass avgPerm avgSign
  rw [← Finset.sum_div]
  have : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  field_simp

end Increment

open Increment

/-- Adding one kick. -/
theorem meanPass_succ (hm : 1 ≤ m) (b : Fin (m + 1) → ℝ) (hb : Generic b) :
    meanPass b = (∑ i, meanPass (others b i)) / (m + 1) + Fd b / (2 * (m + 1)) := by
  have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have key : ((m + 1).factorial * 2 ^ (m + 1) : ℝ) * meanPass b
      = 2 * ((m.factorial * 2 ^ m) * ∑ i, meanPass (others b i))
        + m.factorial * 2 ^ m * Fd b := by
    have step : ∀ π : Equiv.Perm (Fin (m + 1)), ∀ e : Fin (m + 1) → Bool,
        (passages fun j => sg (e j) * b (π j) : ℝ)
          = (fun (v : Fin m → ℝ) (α : ℝ) => (passages v : ℝ)
            + ((if pos v m * (∑ j, v j + α) < 0 then 1 else 0)
              - if pos v m * ∑ j, v j < 0 then 1 else 0))
            (fun j => sg (e j.castSucc) * b (π j.castSucc))
            (sg (e (Fin.last m)) * b (π (Fin.last m))) := by
      intro π e
      refine passages_last (fun j => sg (e j) * b (π j)) ?_
      obtain ⟨⟨i, σ⟩, rfl⟩ := permOf_bijective.2 π
      simp only [permOf_last, permOf_castSucc]
      have h := (gen_facts hm hb i (fun l => e (σ.symm l).castSucc)).2.2.2.2 σ⁻¹ (e (Fin.last m))
      rw [← pos_comp, ← Equiv.sum_comp σ] at h
      simpa [others, mul_comm] using h
    rw [meanPass_eq, Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun e _ => step π e,
      sum_split b (fun (v : Fin m → ℝ) (α : ℝ) => (passages v : ℝ)
            + ((if pos v m * (∑ j, v j + α) < 0 then 1 else 0)
              - if pos v m * ∑ j, v j < 0 then 1 else 0))]
    unfold Fd
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [meanPass_eq, mul_assoc (m.factorial : ℝ), ← sum_last hm hb i]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      nsmul_eq_mul, Finset.mul_sum]
    push_cast
    rfl
  rw [Nat.factorial_succ] at key
  push_cast at key
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have key' : 2 * ((m : ℝ) + 1) * meanPass b = 2 * ∑ i, meanPass (others b i) + Fd b := by
    apply mul_left_cancel₀ (mul_ne_zero hf h2)
    rw [pow_succ] at key
    linear_combination key
  field_simp
  linear_combination key'

end Shepp
