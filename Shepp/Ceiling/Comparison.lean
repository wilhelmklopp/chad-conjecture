import Shepp.Ceiling.Basic
import Shepp.Ceiling.Insertion
import Shepp.Ceiling.SmallEntries

/-! # Integer times against uniform times -/

open MeasureTheory Finset

namespace Shepp

variable {m N : ℕ}

namespace Comparison

theorem sg_sq (e : Bool) : sg e * sg e = 1 := by cases e <;> norm_num [sg]

theorem abs_sg (e : Bool) : |sg e| = 1 := by cases e <;> norm_num [sg]

theorem sg_ne_zero (e : Bool) : sg e ≠ 0 := by cases e <;> norm_num [sg]

theorem avgSign_mono {F G : (Fin m → ℝ) → ℝ} (h : ∀ e : Fin m → Bool, F (fun j => sg (e j)) ≤ G fun j => sg (e j)) :
    avgSign F ≤ avgSign G := by
  unfold avgSign
  exact div_le_div_of_nonneg_right (sum_le_sum fun e _ => h e) (by positivity)

theorem avgSign_congr {F G : (Fin m → ℝ) → ℝ}
    (h : ∀ e : Fin m → Bool, F (fun j => sg (e j)) = G fun j => sg (e j)) :
    avgSign F = avgSign G := by
  unfold avgSign
  rw [sum_congr rfl fun e _ => h e]

theorem avgSign_add (F G : (Fin m → ℝ) → ℝ) :
    avgSign (fun e => F e + G e) = avgSign F + avgSign G := by
  unfold avgSign; rw [sum_add_distrib, add_div]

theorem avgSign_sub (F G : (Fin m → ℝ) → ℝ) :
    avgSign (fun e => F e - G e) = avgSign F - avgSign G := by
  unfold avgSign; rw [sum_sub_distrib, sub_div]

theorem avgSign_mul_left (c : ℝ) (F : (Fin m → ℝ) → ℝ) :
    avgSign (fun e => c * F e) = c * avgSign F := by
  unfold avgSign; rw [← mul_sum, mul_div_assoc]

theorem avgSign_sum {κ : Type*} (s : Finset κ) (F : κ → (Fin m → ℝ) → ℝ) :
    avgSign (fun e => ∑ i ∈ s, F i e) = ∑ i ∈ s, avgSign (F i) := by
  unfold avgSign; rw [sum_comm, sum_div]

theorem avgSign_const (c : ℝ) : avgSign (fun _ : Fin m → ℝ => c) = c := by
  unfold avgSign
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem avgSign_nonneg {F : (Fin m → ℝ) → ℝ} (h : ∀ e : Fin m → Bool, 0 ≤ F fun j => sg (e j)) :
    0 ≤ avgSign F := div_nonneg (sum_nonneg fun e _ => h e) (by positivity)

/-- Splitting off one sign. -/
theorem avgSign_succ (F : (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)) :
    avgSign F = avgSign fun e : Fin m → ℝ =>
      (F (i.insertNth 1 e) + F (i.insertNth (-1) e)) / 2 := by
  unfold avgSign
  have h : ∀ (b : Bool) (e : Fin m → Bool), (fun j => sg ((i.insertNth b e : Fin (m + 1) → Bool) j))
      = i.insertNth (sg b) fun j => sg (e j) := by
    intro b e
    funext j
    refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp
  rw [← (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Bool) i).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.insertNthEquiv_apply, h]
  rw [← sum_add_distrib, pow_succ, ← div_div, sum_div, ← sum_div, sum_div, sum_div, sum_div]
  refine sum_congr rfl fun e _ => ?_
  simp only [sg, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem lin_insertNth (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (x : ℝ) (e : Fin m → ℝ) :
    lin b (i.insertNth x e) = b i * x + lin (others b i) e := by
  unfold lin others
  rw [Fin.sum_univ_succAbove _ i]
  simp

/-- Orthogonality of the signs. -/
theorem avgSign_mul_eq {i j : Fin (m + 1)} : avgSign (fun e : Fin (m + 1) → ℝ => e i * e j)
    = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [← avgSign_const (m := m + 1) 1]
    exact avgSign_congr fun e => sg_sq (e i)
  · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Ne.symm h)
    rw [avgSign_succ _ i, ← avgSign_const (m := m) 0]
    refine avgSign_congr fun e => ?_
    rw [← hl]; simp

open Classical in
/-- The probability that the `i`-th sign decides the sign of the sum. -/
noncomputable def infl (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  avgSign fun e => if |lin (others b i) e| < b i then 1 else 0

theorem infl_nonneg (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : 0 ≤ infl b i := by
  rw [← avgSign_const (m := m) 0]
  refine avgSign_mono fun e => ?_
  split_ifs <;> norm_num

theorem infl_eq {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1)) :
    infl b i = avgSign fun e => e i * Real.sign (lin b e) := by
  classical
  rw [avgSign_succ _ i, infl]
  refine avgSign_congr fun e => ?_
  have hne : ∀ s : ℤ, s = 1 ∨ s = -1 → b i * s + lin (others b i) (fun j => sg (e j)) ≠ 0 := by
    intro s hs
    have h := hb.2 (i.insertNth s fun j => if e j then 1 else -1) ?_
    · rw [Fin.sum_univ_succAbove _ i] at h
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
      convert h using 2
      · ring
      · unfold lin others
        refine sum_congr rfl fun j _ => ?_
        cases h : e j <;> simp [sg, h]
    · intro h0
      have := congrFun h0 i
      simp only [Fin.insertNth_apply_same, Pi.zero_apply] at this
      rcases hs with h | h <;> omega
  have h1 := hne 1 (Or.inl rfl)
  have h2 := hne (-1) (Or.inr rfl)
  push_cast at h1 h2
  simp only [Fin.insertNth_apply_same, lin_insertNth]
  set T := lin (others b i) fun j => sg (e j)
  have hbi := hb.1 i
  by_cases h : |T| < b i
  · rw [ite_eq_left h]
    rw [abs_lt] at h
    rw [Real.sign_of_pos (by linarith), Real.sign_of_neg (by linarith)]
    norm_num
  · rw [ite_eq_right h]
    rw [not_lt, le_abs] at h
    rcases h with h | h
    · have h3 : 0 < b i * -1 + T := lt_of_le_of_ne (by linarith) (Ne.symm h2)
      rw [Real.sign_of_pos (by linarith), Real.sign_of_pos h3]
      norm_num
    · have h3 : b i * 1 + T < 0 := lt_of_le_of_ne (by linarith) h1
      rw [Real.sign_of_neg h3, Real.sign_of_neg (by linarith)]
      norm_num

/-- Bessel's inequality for the sign of the sum. -/
theorem sum_infl_sq_le {b : Fin (m + 1) → ℝ} (hb : Generic b) : ∑ i, infl b i ^ 2 ≤ 1 := by
  have h1 : ∑ i, infl b i ^ 2 = avgSign fun e => (∑ i, infl b i * e i) * Real.sign (lin b e) := by
    have : ∀ i, infl b i ^ 2 = avgSign fun e => infl b i * (e i * Real.sign (lin b e)) := by
      intro i
      rw [avgSign_mul_left, ← infl_eq hb, pow_two]
    simp only [this]
    rw [← avgSign_sum]
    refine avgSign_congr fun e => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have h2 : avgSign (fun e : Fin (m + 1) → ℝ => (∑ i, infl b i * e i) ^ 2)
      = ∑ i, infl b i ^ 2 := by
    have : ∀ e : Fin (m + 1) → ℝ, (∑ i, infl b i * e i) ^ 2
        = ∑ i, ∑ j, infl b i * infl b j * (e i * e j) := by
      intro e
      rw [pow_two, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [this]
    rw [avgSign_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [avgSign_sum]
    simp only [avgSign_mul_left, avgSign_mul_eq]
    simp [pow_two]
  have h3 : avgSign (fun e => (∑ i, infl b i * e i) * Real.sign (lin b e))
      ≤ avgSign fun e => (1 / 2) * (∑ i, infl b i * e i) ^ 2 + 1 / 2 := by
    refine avgSign_mono fun e => ?_
    set A := ∑ i, infl b i * sg (e i)
    rcases Real.sign_apply_eq (lin b fun j => sg (e j)) with h | h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (A - 1), sq_nonneg (A + 1), sq_nonneg A]
  rw [avgSign_add, avgSign_mul_left, avgSign_const, h2, ← h1] at h3
  linarith

theorem PD_nonneg (v : Fin m → ℝ) : 0 ≤ PD v := by
  unfold PD avgPerm
  refine div_nonneg (sum_nonneg fun σ _ => ?_) (Nat.cast_nonneg _)
  split_ifs <;> norm_num

theorem PD_le_one (v : Fin m → ℝ) : PD v ≤ 1 := by
  unfold PD avgPerm
  rw [div_le_one (by exact_mod_cast m.factorial_pos)]
  refine (sum_le_card_nsmul _ _ 1 fun σ _ => ?_).trans ?_
  · dsimp only
    split_ifs <;> norm_num
  · rw [card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem PC_nonneg (v : Fin m → ℝ) : 0 ≤ PC v := measureReal_nonneg

theorem sum_mul_left (c : ℝ) (v : Fin m → ℝ) : ∑ j, c * v j = c * ∑ j, v j := (mul_sum ..).symm

theorem lin_smul (c : ℝ) (v u : Fin m → ℝ) : lin (fun j => c * v j) u = c * lin v u := by
  unfold lin
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem PD_smul {c : ℝ} (hc : 0 < c) (v : Fin m → ℝ) : PD (fun j => c * v j) = PD v := by
  unfold PD
  congr 1
  funext σ
  refine if_congr ?_ rfl rfl
  rw [lin_smul, sum_mul_left, abs_mul, abs_mul, mul_lt_mul_iff_right₀ (abs_pos.2 hc.ne')]

theorem PC_smul {c : ℝ} (hc : 0 < c) (v : Fin m → ℝ) : PC (fun j => c * v j) = PC v := by
  unfold PC
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  rw [lin_smul, sum_mul_left, abs_mul, abs_mul, mul_lt_mul_iff_right₀ (abs_pos.2 hc.ne')]

theorem generic_smul {c : ℝ} (hc : 0 < c) {b : Fin N → ℝ} (hb : Generic b) :
    Generic fun j => c * b j := by
  refine ⟨fun j => mul_pos hc (hb.1 j), fun z hz h => hb.2 z hz ?_⟩
  have : c * ∑ j, (z j : ℝ) * b j = 0 := by
    rw [mul_sum, ← h]
    exact sum_congr rfl fun j _ => by ring
  exact (mul_eq_zero.1 this).resolve_left hc.ne'

/-- `Fd - Fc` does not change under scaling. -/
theorem sub_smul {c : ℝ} (hc : 0 < c) (b : Fin (m + 1) → ℝ) :
    Fd (fun j => c * b j) - Fc (fun j => c * b j) = Fd b - Fc b := by
  classical
  unfold Fd Fc
  have h1 : ∀ i, others (fun j => c * b j) i = fun j => c * others b i j := fun i => rfl
  have h2 : ∀ i (e : Fin m → ℝ), (fun j => c * others b i j * e j)
      = fun j => c * (others b i j * e j) := fun i e => by funext j; ring
  simp only [h1, h2, PD_smul hc, PC_smul hc, lin_smul, abs_mul, abs_of_pos hc,
    mul_lt_mul_iff_right₀ hc]

theorem rpow_le_of_nonpos {x : ℝ} (hx : 1 ≤ x) {a b : ℝ} (h : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx h

/-- The comparison for normalised magnitudes and `m ≥ 1024`. -/
theorem large_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (b : Fin (m + 1) → ℝ), 1024 ≤ m → Generic b →
    ∑ j, b j ^ 2 = 1 → Fd b - Fc b ≤ C * (m : ℝ) ^ (-(1 / 24) : ℝ) := by
  classical
  obtain ⟨C₁, h₁⟩ := exists_insertion_bound
  obtain ⟨C₂, h₂⟩ := exists_small_bound
  set K := max |C₁| |C₂|
  have hK : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨8 + 4 * K, by positivity, fun m b hm hb hnorm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hmR : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (1 : ℝ) ≤ m := by linarith
  have hx0 : (0 : ℝ) < m := by linarith
  set x : ℝ := (m : ℝ) with hxdef
  set B := univ.filter fun i : Fin (m + 1) => x ^ (-(1 / 5) : ℝ) < b i
  -- the difference as one sum
  have hdiff : Fd b - Fc b = ∑ i, avgSign fun e : Fin m → ℝ =>
      if |lin (others b i) e| < b i then
        PD (fun j => others b i j * e j) - PC (fun j => others b i j * e j) else 0 := by
    unfold Fd Fc
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← avgSign_sub]
    refine avgSign_congr fun e => ?_
    split_ifs <;> simp
  -- the bound for each index
  have hterm : ∀ (i : Fin (m + 1)) (D : ℝ), (∀ e : Fin m → Bool,
      |lin (others b i) fun j => sg (e j)| < b i →
        PD (fun j => others b i j * sg (e j)) - PC (fun j => others b i j * sg (e j)) ≤ D) →
      (avgSign fun e : Fin m → ℝ => if |lin (others b i) e| < b i then
        PD (fun j => others b i j * e j) - PC (fun j => others b i j * e j) else 0)
        ≤ D * infl b i := by
    intro i D hD
    rw [infl, ← avgSign_mul_left]
    refine avgSign_mono fun e => ?_
    split_ifs with h
    · rw [mul_one]; exact hD e h
    · simp
  have hvne : ∀ i (e : Fin m → Bool) j, others b i j * sg (e j) ≠ 0 := fun i e j =>
    mul_ne_zero (hb.1 _).ne' (sg_ne_zero _)
  have habs : ∀ i (e : Fin m → Bool) j, |others b i j * sg (e j)| = others b i j := fun i e j => by
    rw [abs_mul, abs_sg, mul_one]; exact abs_of_pos (hb.1 _)
  have hsq : ∀ i (e : Fin m → Bool), ∑ j, (others b i j * sg (e j)) ^ 2 = 1 - b i ^ 2 := by
    intro i e
    have : ∀ j, (others b i j * sg (e j)) ^ 2 = b (i.succAbove j) ^ 2 := fun j => by
      rw [mul_pow, pow_two (sg _), sg_sq, mul_one]; rfl
    simp only [this]
    rw [← hnorm, Fin.sum_univ_succAbove _ i]; ring
  -- numerical facts about powers of `x`
  have p1 : x ^ (-(1 / 5) : ℝ) ≤ 1 / 4 := by
    have : x ^ (-(1 / 5) : ℝ) ≤ (1024 : ℝ) ^ (-(1 / 5) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hmR (by norm_num)
    refine this.trans (le_of_eq ?_)
    rw [show (1024 : ℝ) = (4 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have p5 : (x ^ (-(1 / 5) : ℝ)) ^ 2 = x ^ (-(2 / 5) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hpos : ∀ a : ℝ, 0 < x ^ a := fun a => Real.rpow_pos_of_pos hx0 a
  -- indices with a small magnitude
  have hsmall : ∀ i, i ∉ B → (avgSign fun e : Fin m → ℝ => if |lin (others b i) e| < b i then
        PD (fun j => others b i j * e j) - PC (fun j => others b i j * e j) else 0)
        ≤ (K * (2 * b i * x ^ (-(1 / 24) : ℝ) + x ^ (-(13 / 24) : ℝ))) * infl b i := by
    intro i hi
    have hbi : b i ≤ x ^ (-(1 / 5) : ℝ) := by
      by_contra h
      exact hi (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩)
    have hbi0 := hb.1 i
    have hbi2 : b i ^ 2 ≤ x ^ (-(2 / 5) : ℝ) := by
      rw [← p5]; exact pow_le_pow_left₀ hbi0.le hbi 2
    refine hterm i _ fun e he => ?_
    set v : Fin m → ℝ := fun j => others b i j * sg (e j) with hv
    have hT : |∑ j, v j| < b i := he
    have hT0 := abs_nonneg (∑ j, v j)
    by_cases hbig : ∃ j, x ^ (-(7 / 24) : ℝ) < |v j|
    · obtain ⟨j, hj⟩ := hbig
      have h := h₁ m v hm1 (hvne i e) (by rw [hsq]; nlinarith) (by rw [hsq]; nlinarith [sq_nonneg (b i)])
        (by linarith) j
      have q1 : x ^ (-(1 / 3) : ℝ) / |v j| ≤ x ^ (-(1 / 24) : ℝ) := by
        rw [div_le_iff₀ ((hpos _).trans hj)]
        calc x ^ (-(1 / 3) : ℝ) = x ^ (-(1 / 24) : ℝ) * x ^ (-(7 / 24) : ℝ) := by
              rw [← Real.rpow_add hx0]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left hj.le (hpos _).le
      have q2 : x ^ (-(1 / 4) : ℝ) ≤ x ^ (-(1 / 24) : ℝ) := rpow_le_of_nonpos hx (by norm_num)
      have q3 : x ^ (-(7 / 8) : ℝ) / |v j| ≤ x ^ (-(13 / 24) : ℝ) := by
        rw [div_le_iff₀ ((hpos _).trans hj)]
        calc x ^ (-(7 / 8) : ℝ) ≤ x ^ (-(13 / 24) + -(7 / 24) : ℝ) :=
              rpow_le_of_nonpos hx (by norm_num)
          _ = x ^ (-(13 / 24) : ℝ) * x ^ (-(7 / 24) : ℝ) := Real.rpow_add hx0 _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hj.le (hpos _).le
      set Q := |∑ j, v j| * (x ^ (-(1 / 3) : ℝ) / |v j| + x ^ (-(1 / 4) : ℝ))
        + x ^ (-(7 / 8) : ℝ) / |v j| with hQ
      have hQ0 : 0 ≤ Q := by positivity
      have hQ1 : Q ≤ 2 * b i * x ^ (-(1 / 24) : ℝ) + x ^ (-(13 / 24) : ℝ) := by
        have : |∑ j, v j| * (x ^ (-(1 / 3) : ℝ) / |v j| + x ^ (-(1 / 4) : ℝ))
            ≤ b i * (x ^ (-(1 / 24) : ℝ) + x ^ (-(1 / 24) : ℝ)) :=
          mul_le_mul hT.le (add_le_add q1 q2) (by positivity) hbi0.le
        rw [hQ]; linarith
      have hC : C₁ * Q ≤ K * Q :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) hQ0
      have hKQ := mul_le_mul_of_nonneg_left hQ1 hK
      linarith
    · push Not at hbig
      have h := h₂ m v hm1 (hvne i e) hbig (by rw [hsq]; linarith)
        (by rw [hsq]; nlinarith [sq_nonneg (b i)]) (by linarith)
      set Q := |∑ j, v j| * x ^ (-(1 / 24) : ℝ) + x ^ (-(13 / 24) : ℝ) with hQ
      have hQ0 : 0 ≤ Q := by have := hpos (-(1 / 24)); have := hpos (-(13 / 24)); positivity
      have hQ1 : Q ≤ 2 * b i * x ^ (-(1 / 24) : ℝ) + x ^ (-(13 / 24) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hT.le (hpos (-(1 / 24))).le
        have := mul_pos hbi0 (hpos (-(1 / 24)))
        rw [hQ]; linarith
      have hC : C₂ * Q ≤ K * Q :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hQ0
      have hKQ := mul_le_mul_of_nonneg_left hQ1 hK
      linarith
  have hlarge : ∀ i ∈ B, (avgSign fun e : Fin m → ℝ => if |lin (others b i) e| < b i then
        PD (fun j => others b i j * e j) - PC (fun j => others b i j * e j) else 0)
        ≤ (8 * x ^ (-(1 / 4) : ℝ)) * infl b i := by
    intro i _
    refine hterm i _ fun e _ => ?_
    have := PD_le hm1 _ (hvne i e)
    linarith
  -- sums of the influences
  have hI := sum_infl_sq_le hb
  have hI0 := infl_nonneg b
  have hBcard : (#B : ℝ) ≤ x ^ (2 / 5 : ℝ) := by
    have h1 : ∑ i ∈ B, x ^ (-(2 / 5) : ℝ) ≤ ∑ i ∈ B, b i ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      rw [← p5]
      exact pow_le_pow_left₀ (hpos _).le (mem_filter.1 hi).2.le 2
    have h2 : ∑ i ∈ B, b i ^ 2 ≤ 1 := by
      rw [← hnorm]
      exact sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
    rw [sum_const, nsmul_eq_mul] at h1
    have h3 : (#B : ℝ) * x ^ (-(2 / 5) : ℝ) ≤ 1 := h1.trans h2
    rwa [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_one (hpos _)] at h3
  have hBsum : ∑ i ∈ B, infl b i ≤ x ^ (1 / 5 : ℝ) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := B) (f := infl b)
    have h2 : ∑ i ∈ B, infl b i ^ 2 ≤ 1 :=
      (sum_le_univ_sum_of_nonneg fun i => sq_nonneg _).trans hI
    have h3 : (∑ i ∈ B, infl b i) ^ 2 ≤ (x ^ (1 / 5 : ℝ)) ^ 2 := by
      have e : (x ^ (1 / 5 : ℝ)) ^ 2 = x ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      rw [e]
      have : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
      nlinarith
    exact (pow_le_pow_iff_left₀ (sum_nonneg fun i _ => hI0 i) (hpos _).le two_ne_zero).1 h3
  have hbI : ∑ i, b i * infl b i ≤ 1 := by
    have h1 : ∑ i, b i * infl b i ≤ ∑ i, (b i ^ 2 + infl b i ^ 2) / 2 :=
      sum_le_sum fun i _ => by nlinarith [sq_nonneg (b i - infl b i)]
    rw [← sum_div, sum_add_distrib, hnorm] at h1
    linarith
  have hsumI : ∑ i, infl b i ≤ 2 * x ^ (1 / 2 : ℝ) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (m + 1)))) (f := infl b)
    rw [card_univ, Fintype.card_fin] at h1
    push_cast at h1
    have h3 : (∑ i, infl b i) ^ 2 ≤ (2 * x ^ (1 / 2 : ℝ)) ^ 2 := by
      have e : (2 * x ^ (1 / 2 : ℝ)) ^ 2 = 4 * x := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)), ← Real.rpow_mul hx0.le]; norm_num
      rw [e]
      nlinarith
    exact (pow_le_pow_iff_left₀ (sum_nonneg fun i _ => hI0 i)
      (by have := hpos (1 / 2); positivity) two_ne_zero).1 h3
  have h13 : x ^ (-(13 / 24) : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (-(1 / 24) : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have h20 : x ^ (-(1 / 4) : ℝ) * x ^ (1 / 5 : ℝ) ≤ x ^ (-(1 / 24) : ℝ) := by
    rw [← Real.rpow_add hx0]; exact rpow_le_of_nonpos hx (by norm_num)
  have hc24 := hpos (-(1 / 24))
  have hc13 := hpos (-(13 / 24))
  rw [hdiff, ← sum_add_sum_compl B]
  have s1 := sum_le_sum hlarge
  rw [← mul_sum] at s1
  have s2 : ∑ i ∈ Bᶜ, (avgSign fun e : Fin m → ℝ => if |lin (others b i) e| < b i then
        PD (fun j => others b i j * e j) - PC (fun j => others b i j * e j) else 0)
      ≤ ∑ i, (K * (2 * b i * x ^ (-(1 / 24) : ℝ) + x ^ (-(13 / 24) : ℝ))) * infl b i := by
    refine (sum_le_sum fun i hi => hsmall i (mem_compl.1 hi)).trans ?_
    refine sum_le_univ_sum_of_nonneg fun i => ?_
    have := hb.1 i
    have := hI0 i
    positivity
  have s3 : ∑ i, (K * (2 * b i * x ^ (-(1 / 24) : ℝ) + x ^ (-(13 / 24) : ℝ))) * infl b i
      = K * (2 * x ^ (-(1 / 24) : ℝ) * ∑ i, b i * infl b i
        + x ^ (-(13 / 24) : ℝ) * ∑ i, infl b i) := by
    rw [mul_add, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have s4 : 2 * x ^ (-(1 / 24) : ℝ) * ∑ i, b i * infl b i + x ^ (-(13 / 24) : ℝ) * ∑ i, infl b i
      ≤ 4 * x ^ (-(1 / 24) : ℝ) := by
    have a1 : 2 * x ^ (-(1 / 24) : ℝ) * ∑ i, b i * infl b i ≤ 2 * x ^ (-(1 / 24) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hbI (by positivity)
    have a2 : x ^ (-(13 / 24) : ℝ) * ∑ i, infl b i ≤ x ^ (-(13 / 24) : ℝ) * (2 * x ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsumI hc13.le
    linarith
  have s5 : 8 * x ^ (-(1 / 4) : ℝ) * ∑ i ∈ B, infl b i ≤ 8 * x ^ (-(1 / 24) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hBsum (hpos (-(1 / 4))).le
    linarith
  have s6 := mul_le_mul_of_nonneg_left s4 hK
  rw [s3] at s2
  linarith

theorem sub_le_card (b : Fin (m + 1) → ℝ) : Fd b - Fc b ≤ m + 1 := by
  classical
  have h1 : Fd b ≤ ∑ _i : Fin (m + 1), (1 : ℝ) := by
    refine sum_le_sum fun i _ => ?_
    rw [← avgSign_const (m := m) 1]
    refine avgSign_mono fun e => ?_
    split_ifs
    · exact PD_le_one _
    · norm_num
  have h2 : 0 ≤ Fc b := by
    refine sum_nonneg fun i _ => avgSign_nonneg fun e => ?_
    split_ifs
    · exact PC_nonneg _
    · norm_num
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  push_cast at h1
  linarith

end Comparison

open Comparison in
/-- The increments with integer times exceed those with uniform times by a summable amount. -/
theorem exists_comparison : ∃ C : ℝ, ∀ (m : ℕ) (b : Fin (m + 1) → ℝ), 1 ≤ m → Generic b →
    Fd b ≤ Fc b + C * (m : ℝ) ^ (-(1 / 24) : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := large_bound
  refine ⟨C + 1025 * 1024, fun m b hm hb => ?_⟩
  have hx : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : (0 : ℝ) < m := by linarith
  have hp : 0 < (m : ℝ) ^ (-(1 / 24) : ℝ) := Real.rpow_pos_of_pos hx0 _
  by_cases h : 1024 ≤ m
  · have hs : 0 < ∑ j, b j ^ 2 :=
      sum_pos (fun j _ => pow_pos (hb.1 j) 2) univ_nonempty
    have hc : 0 < (√(∑ j, b j ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hs)
    have := hC m _ h (generic_smul hc hb) (by
      simp only [mul_pow]
      rw [← mul_sum, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne'])
    rw [sub_smul hc] at this
    nlinarith
  · have h1 := sub_le_card b
    have h2 : (m : ℝ) ≤ 1024 := by exact_mod_cast (not_le.1 h).le
    have h3 : (1024 : ℝ)⁻¹ ≤ (m : ℝ) ^ (-(1 / 24) : ℝ) := by
      calc (1024 : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hx0 h2
        _ = (m : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
        _ ≤ _ := rpow_le_of_nonpos hx (by norm_num)
    have h4 : (1025 : ℝ) ≤ 1025 * 1024 * (m : ℝ) ^ (-(1 / 24) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1025 * 1024)
      norm_num at this ⊢
      linarith
    nlinarith

end Shepp
