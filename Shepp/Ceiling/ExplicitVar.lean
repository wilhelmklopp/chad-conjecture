import Shepp.Ceiling.ExplicitCoupling

/-!
# The variance of the swap statistic with a sharp constant

For `m ≥ 64` the variance is at most `0.22 A² + 5.8 / m`, where `A` bounds the entries.
-/

open MeasureTheory Finset

namespace Shepp.Swap

variable {m : ℕ}

local macro "fsr" : tactic => `(tactic| first | (field_simp; ring) | field_simp)

/-- The mean of a function of two entries that vanishes on the diagonal. -/
lemma pair_sum (x : Fin m → ℝ) (f : ℝ → ℝ → ℝ) (hf : ∀ y, f y y = 0) {a b : Fin m} (hab : a ≠ b) :
    (m : ℝ) * ((m : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin m), f (x (τ a)) (x (τ b))
      = m.factorial * ∑ i, ∑ j, f (x i) (x j) := by
  have hm1 : 1 ≤ m := by have := a.2; omega
  have inv : ∀ a' b' : Fin m, a' ≠ b' →
      ∑ τ : Equiv.Perm (Fin m), f (x (τ a')) (x (τ b'))
        = ∑ τ : Equiv.Perm (Fin m), f (x (τ a)) (x (τ b)) := by
    intro a' b' h'
    obtain ⟨σ, h1, h2⟩ := Coupling.exists_perm hab h'
    rw [← sum_mul_right (fun τ => f (x (τ a)) (x (τ b))) σ]
    refine sum_congr rfl fun τ _ => ?_
    simp only [Equiv.Perm.mul_apply, h1, h2]
  have hrow : ∀ a' : Fin m, ∑ b' : Fin m, ∑ τ : Equiv.Perm (Fin m), f (x (τ a')) (x (τ b'))
      = ((m : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin m), f (x (τ a)) (x (τ b)) := by
    intro a'
    have z0 : ∑ τ : Equiv.Perm (Fin m), f (x (τ a')) (x (τ a')) = 0 := by simp [hf]
    rw [← sum_erase (univ : Finset (Fin m))
      (f := fun b' => ∑ τ : Equiv.Perm (Fin m), f (x (τ a')) (x (τ b'))) (a := a') z0,
      sum_congr rfl fun b' hb' => inv a' b' (ne_of_mem_erase hb').symm, sum_const,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hm1, Nat.cast_one]
  have tot : ∑ a' : Fin m, ∑ b' : Fin m, ∑ τ : Equiv.Perm (Fin m), f (x (τ a')) (x (τ b'))
      = m.factorial * ∑ i, ∑ j, f (x i) (x j) := by
    calc _ = ∑ τ : Equiv.Perm (Fin m), ∑ a' : Fin m, ∑ b' : Fin m, f (x (τ a')) (x (τ b')) := by
          rw [sum_congr rfl fun a' _ => sum_comm]
          exact sum_comm
      _ = ∑ _τ : Equiv.Perm (Fin m), ∑ i, ∑ j, f (x i) (x j) := by
          refine sum_congr rfl fun τ _ => ?_
          rw [← Equiv.sum_comp τ (fun i => ∑ j, f (x i) (x j))]
          exact sum_congr rfl fun a' _ => Equiv.sum_comp τ (fun j => f (x (τ a')) (x j))
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← tot, sum_congr rfl fun a' _ => hrow a', sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

section

variable {x : Fin m → ℝ} (h0 : ∑ j, x j = 0) (h2 : ∑ j, x j ^ 2 = 1)

include h0 h2

lemma P4_diag {a b : Fin m} (hab : a ≠ b) :
    (m : ℝ) * ((m : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ a b
      = m.factorial * (2 * m * ∑ j, x j ^ 4 + 6) := by
  have h := pair_sum x (fun y z => (y - z) ^ 2 * (y - z) ^ 2) (fun y => by simp) hab
  refine h.trans ?_
  congr 1
  have e : ∀ i j, (x i - x j) ^ 2 * (x i - x j) ^ 2 = x i ^ 4 - 4 * x i ^ 3 * x j
      + 6 * x i ^ 2 * x j ^ 2 - 4 * x i * x j ^ 3 + x j ^ 4 := fun i j => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h0, h2, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma P4_nbr {a b c : Fin m} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hm : 3 ≤ m) :
    (((m : ℝ) - 1) * ((m : ℝ) - 2)) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ a c
      ≤ m.factorial * (m * ∑ j, x j ^ 4 + 3) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hS : ∀ d ∈ (univ.erase a).erase b, ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ a d
      = ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ a c := by
    intro d hd
    have hdb := ne_of_mem_erase hd
    have hda := ne_of_mem_erase (mem_of_mem_erase hd)
    exact P4_move_d x hda hdb hda hca hcb hca
  have hcard : (((univ.erase a).erase b : Finset (Fin m)).card : ℝ) = (m : ℝ) - 2 := by
    rw [card_erase_of_mem (by simp [hab.symm]), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, show m - 1 - 1 = m - 2 by omega, Nat.cast_sub (by omega)]
    norm_num
  have h1 : ((m : ℝ) - 2) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ a c
      ≤ ∑ τ : Equiv.Perm (Fin m), u x τ a b * (m * x (τ a) ^ 2 + 1) := by
    rw [← hcard, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl hS, sum_comm]
    refine sum_le_sum fun τ _ => ?_
    rw [← mul_sum, ← sum_u_row h0 h2 τ a]
    refine mul_le_mul_of_nonneg_left ?_ (u_nonneg x τ a b)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ => u_nonneg x τ a d
  have h := pair_sum x (fun y z => (y - z) ^ 2 * (m * y ^ 2 + 1)) (fun y => by simp) hab
  have h3 : ∑ i, ∑ j, (x i - x j) ^ 2 * (m * x i ^ 2 + 1) = m * (m * ∑ j, x j ^ 4 + 3) := by
    have e : ∀ i j, (x i - x j) ^ 2 * (m * x i ^ 2 + 1) = (m * x i ^ 4 + x i ^ 2)
        - 2 * (m * x i ^ 3 + x i) * x j + (m * x i ^ 2 + 1) * x j ^ 2 := fun i j => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h0, h2, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h3] at h
  have h4 : ((m : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * (m * x (τ a) ^ 2 + 1)
      = m.factorial * (m * ∑ j, x j ^ 4 + 3) := by
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    refine mul_left_cancel₀ hm0 ?_
    have : ∑ τ : Equiv.Perm (Fin m), u x τ a b * (m * x (τ a) ^ 2 + 1)
        = ∑ τ : Equiv.Perm (Fin m), (x (τ a) - x (τ b)) ^ 2 * (m * x (τ a) ^ 2 + 1) := rfl
    rw [this]
    linarith
  rw [← h4, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

lemma sum_u_S_le' (τ : Equiv.Perm (Fin m)) {a b : Fin m} (hab : a ≠ b) :
    ∑ c ∈ (univ.erase a).erase b, ∑ d ∈ (univ.erase a).erase b, u x τ c d
      ≤ 2 * (((univ.erase a).erase b : Finset (Fin m)).card : ℝ)
        * (1 - x (τ a) ^ 2 - x (τ b) ^ 2) := by
  have e2 : ∑ b, x (τ b) ^ 2 = 1 := (Equiv.sum_comp τ (fun j => x j ^ 2)).trans h2
  have h : ∑ c ∈ (univ.erase a).erase b, ∑ d ∈ (univ.erase a).erase b, u x τ c d
      = 2 * (((univ.erase a).erase b : Finset (Fin m)).card : ℝ)
          * ∑ c ∈ (univ.erase a).erase b, x (τ c) ^ 2
        - 2 * (∑ c ∈ (univ.erase a).erase b, x (τ c)) ^ 2 :=
    sum_sq_diff _ (fun c => x (τ c))
  have h3 : ∑ c ∈ (univ.erase a).erase b, x (τ c) ^ 2 = 1 - x (τ a) ^ 2 - x (τ b) ^ 2 := by
    rw [← e2, ← add_sum_erase univ (fun c => x (τ c) ^ 2) (mem_univ a),
      ← add_sum_erase (univ.erase a) (fun c => x (τ c) ^ 2) (mem_erase.2 ⟨hab.symm, mem_univ b⟩)]
    ring
  rw [h, h3]
  nlinarith [sq_nonneg (∑ c ∈ (univ.erase a).erase b, x (τ c))]

lemma P4_far_le' {a b c d : Fin m} (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hcd : c ≠ d) (hm : 4 ≤ m) :
    ((m : ℝ) - 1) * ((m : ℝ) - 3) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d
      ≤ 4 * m.factorial * (1 - ∑ j, x j ^ 4) := by
  have hM : (4 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), S = (Finset.univ.erase a).erase b := ⟨_, rfl⟩
  have hcard : S.card = m - 2 := by
    rw [hS, Finset.card_erase_of_mem (by simp [hab.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcardR : (S.card : ℝ) = (m : ℝ) - 2 := by
    rw [hcard, Nat.cast_sub (by omega)]; norm_num
  have c3 : ((m - 2 - 1 : ℕ) : ℝ) = (m : ℝ) - 3 := by
    rw [show m - 2 - 1 = m - 3 by omega, Nat.cast_sub (by omega)]; norm_num
  have memS : ∀ e : Fin m, e ∈ S → e ≠ b ∧ e ≠ a := by
    intro e he; rw [hS] at he
    exact ⟨Finset.ne_of_mem_erase he, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he)⟩
  have hrow : ∀ c' ∈ S, ∑ d' ∈ S, ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
      = ((m : ℝ) - 3) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d := by
    intro c' hc'
    have hc'' := memS c' hc'
    have z0 : ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' c' = 0 := by simp [u_self]
    have e := Finset.sum_erase S
      (f := fun d' => ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d') (a := c') z0
    have hall : ∀ d' ∈ S.erase c', ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
        = ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d := by
      intro d' hd'
      have hd1 := Finset.ne_of_mem_erase hd'
      have hd2 := memS d' (Finset.mem_of_mem_erase hd')
      exact (P4_far x hca hcb hda hdb hcd hc''.2 hc''.1 hd2.2 hd2.1 hd1.symm).symm
    rw [← e, Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_erase_of_mem hc', hcard,
      nsmul_eq_mul, c3]
  have hsum : ∑ c' ∈ S, ∑ d' ∈ S, ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
      = ((m : ℝ) - 2) * (((m : ℝ) - 3) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d) := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hcardR]
  have hle : ∑ c' ∈ S, ∑ d' ∈ S, ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
      ≤ ∑ τ : Equiv.Perm (Fin m),
        u x τ a b * (2 * ((m : ℝ) - 2) * (1 - x (τ a) ^ 2 - x (τ b) ^ 2)) := by
    have e : ∑ c' ∈ S, ∑ d' ∈ S, ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
        = ∑ τ : Equiv.Perm (Fin m), u x τ a b * ∑ c' ∈ S, ∑ d' ∈ S, u x τ c' d' := by
      calc ∑ c' ∈ S, ∑ d' ∈ S, ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c' d'
          = ∑ c' ∈ S, ∑ τ : Equiv.Perm (Fin m), ∑ d' ∈ S, u x τ a b * u x τ c' d' :=
            Finset.sum_congr rfl fun c' _ => Finset.sum_comm
        _ = ∑ τ : Equiv.Perm (Fin m), ∑ c' ∈ S, ∑ d' ∈ S, u x τ a b * u x τ c' d' :=
            Finset.sum_comm
        _ = _ := by simp only [Finset.mul_sum]
    rw [e]
    refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (u_nonneg x τ a b)
    have := sum_u_S_le' h0 h2 τ hab
    rw [← hS, hcardR] at this; exact this
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ τ : Equiv.Perm (Fin m), u x τ a b * (x (τ a) ^ 2 + x (τ b) ^ 2) :=
    ⟨_, rfl⟩
  have hsplit : ∑ τ : Equiv.Perm (Fin m),
        u x τ a b * (2 * ((m : ℝ) - 2) * (1 - x (τ a) ^ 2 - x (τ b) ^ 2))
      = 2 * ((m : ℝ) - 2) * (∑ τ : Equiv.Perm (Fin m), u x τ a b - W) := by
    rw [hW, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun τ _ => by ring
  have hU := sum_u_pair h0 h2 hab
  have hW2 : (m : ℝ) * (((m : ℝ) - 1) * W) = m.factorial * (2 * m * ∑ j, x j ^ 4 + 2) := by
    have h := pair_sum x (fun y z => (y - z) ^ 2 * (y ^ 2 + z ^ 2)) (fun y => by simp) hab
    have e0 : ∑ τ : Equiv.Perm (Fin m), (x (τ a) - x (τ b)) ^ 2 * (x (τ a) ^ 2 + x (τ b) ^ 2) = W :=
      hW.symm
    rw [e0] at h
    rw [← mul_assoc]
    refine h.trans ?_
    congr 1
    have e : ∀ i j, (x i - x j) ^ 2 * (x i ^ 2 + x j ^ 2) = x i ^ 4 - 2 * x i ^ 3 * x j
        + 2 * x i ^ 2 * x j ^ 2 - 2 * x i * x j ^ 3 + x j ^ 4 := fun i j => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h0, h2, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hF : (0 : ℝ) ≤ m.factorial := Nat.cast_nonneg _
  have hW3 : 2 * m.factorial * ∑ j, x j ^ 4 ≤ ((m : ℝ) - 1) * W := by
    refine le_of_mul_le_mul_left (a := (m : ℝ)) ?_ (by linarith)
    rw [hW2]
    linarith
  rw [hsum, hsplit] at hle
  have hle2 : ((m : ℝ) - 3) * ∑ τ : Equiv.Perm (Fin m), u x τ a b * u x τ c d
      ≤ 2 * (∑ τ : Equiv.Perm (Fin m), u x τ a b - W) := by
    refine le_of_mul_le_mul_left (a := (m : ℝ) - 2) ?_ (by linarith)
    linarith
  have hle3 := mul_le_mul_of_nonneg_left hle2 (by linarith : (0 : ℝ) ≤ (m : ℝ) - 1)
  linarith

end

/-- Weights for the pairs of swaps that meet. -/
noncomputable def near' (s s' : Fin m) : ℝ :=
  2 * (if (s' : ℕ) = (s : ℕ) then 1 else 0) + (if (s' : ℕ) = (s : ℕ) + 1 then 1 else 0)
    + (if (s' : ℕ) + 1 = (s : ℕ) then 1 else 0)

lemma near'_nonneg (s s' : Fin m) : 0 ≤ near' s s' := by
  unfold near'; split_ifs <;> norm_num

lemma sum_near'_le (s : Fin m) : ∑ s' : Fin m, near' s s' ≤ 4 := by
  unfold near'
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← mul_sum]
  have h1 : ∑ s' : Fin m, (if (s' : ℕ) = (s : ℕ) then (1 : ℝ) else 0) ≤ 1 :=
    sum_ind_le_one (fun s' : Fin m => (s' : ℕ)) Fin.val_injective (s : ℕ)
  have h2 : ∑ s' : Fin m, (if (s' : ℕ) = (s : ℕ) + 1 then (1 : ℝ) else 0) ≤ 1 :=
    sum_ind_le_one (fun s' : Fin m => (s' : ℕ)) Fin.val_injective ((s : ℕ) + 1)
  have h3 : ∑ s' : Fin m, (if (s' : ℕ) + 1 = (s : ℕ) then (1 : ℝ) else 0) ≤ 1 :=
    sum_ind_le_one (fun s' : Fin m => (s' : ℕ) + 1)
      (fun a b h => Fin.val_injective (Nat.add_right_cancel h)) (s : ℕ)
  linarith

lemma near'_comm (s s' : Fin m) : near' s s' = near' s' s := by
  unfold near'
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma sum_cf_sq : ∑ s : Fin m, cf s ^ 2
    = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 1) * ((m : ℝ) ^ 2 + 1) / 30 := by
  have h : ∀ (M : ℝ) (k : ℕ), ∑ s ∈ range k, (((s : ℝ) + 1) * (M - 1 - s)) ^ 2
      = M ^ 2 * (k * (k + 1) * (2 * k + 1)) / 6 - 2 * M * (k * (k + 1) / 2) ^ 2
        + k * (k + 1) * (2 * k + 1) * (3 * k ^ 2 + 3 * k - 1) / 30 := by
    intro M k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  unfold cf
  rw [Fin.sum_univ_eq_sum_range (fun s : ℕ => (((s : ℝ) + 1) * ((m : ℝ) - 1 - s)) ^ 2) m, h]
  ring

lemma sum_cf_near'_le : ∑ s : Fin m, ∑ s' : Fin m, cf s * cf s' * near' s s'
    ≤ 4 * ∑ s : Fin m, cf s ^ 2 := by
  have h1 : ∑ s : Fin m, ∑ s' : Fin m, cf s * cf s' * near' s s'
      ≤ ∑ s : Fin m, ∑ s' : Fin m, (cf s ^ 2 / 2 * near' s s' + cf s' ^ 2 / 2 * near' s s') :=
    sum_le_sum fun s _ => sum_le_sum fun s' _ => by
      nlinarith [near'_nonneg s s', mul_nonneg (near'_nonneg s s') (sq_nonneg (cf s - cf s'))]
  have h2 : ∑ s : Fin m, ∑ s' : Fin m, cf s ^ 2 / 2 * near' s s' ≤ 2 * ∑ s : Fin m, cf s ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sum]
    nlinarith [sum_near'_le s, sq_nonneg (cf s)]
  have h3 : ∑ s : Fin m, ∑ s' : Fin m, cf s' ^ 2 / 2 * near' s s'
      = ∑ s : Fin m, ∑ s' : Fin m, cf s ^ 2 / 2 * near' s s' := by
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun s' _ => by rw [near'_comm]
  simp only [sum_add_distrib] at h1
  linarith

lemma pair_bound' {x : Fin m → ℝ} (h0 : ∑ j, x j = 0) (h2 : ∑ j, x j ^ 2 = 1) (hm : 6 ≤ m)
    (hV1 : ∑ j, x j ^ 4 ≤ 1) (s s' : Fin m) :
    cf s * cf s' * ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s')
      ≤ cf s * cf s' * (4 * m.factorial * (1 - ∑ j, x j ^ 4) / (((m : ℝ) - 1) * ((m : ℝ) - 3)))
        + cf s * cf s' * near' s s'
          * (m.factorial * (m * ∑ j, x j ^ 4 + 3) / (((m : ℝ) - 1) * ((m : ℝ) - 2))) := by
  have hM : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hF : (0 : ℝ) ≤ m.factorial := Nat.cast_nonneg _
  have hV : 0 ≤ ∑ j, x j ^ 4 := Finset.sum_nonneg fun j _ => by positivity
  set V := ∑ j, x j ^ 4 with hVdef
  have hB1 : 0 ≤ 4 * (m.factorial : ℝ) * (1 - V) / (((m : ℝ) - 1) * ((m : ℝ) - 3)) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hp12 : 0 < ((m : ℝ) - 1) * ((m : ℝ) - 2) := mul_pos (by linarith) (by linarith)
  have hB2 : 0 ≤ (m.factorial : ℝ) * (m * V + 3) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) :=
    div_nonneg (by positivity) hp12.le
  by_cases hs : (s : ℕ) + 1 < m
  swap
  · rw [cf_of_not_lt hs]; simp
  by_cases hs' : (s' : ℕ) + 1 < m
  swap
  · rw [cf_of_not_lt hs']; simp
  have hc : 0 ≤ cf s * cf s' := mul_nonneg (cf_nonneg s) (cf_nonneg s')
  have hab : s ≠ nx s := by
    rw [nx_of_lt hs]; exact Fin.ne_of_val_ne (show (s : ℕ) ≠ (s : ℕ) + 1 by omega)
  have hab' : s' ≠ nx s' := by
    rw [nx_of_lt hs']; exact Fin.ne_of_val_ne (show (s' : ℕ) ≠ (s' : ℕ) + 1 by omega)
  have fin : ∀ w : ℝ, near' s s' = w →
      ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s')
        ≤ w * ((m.factorial : ℝ) * (m * V + 3) / (((m : ℝ) - 1) * ((m : ℝ) - 2))) →
      cf s * cf s' * ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s')
        ≤ cf s * cf s' * (4 * m.factorial * (1 - V) / (((m : ℝ) - 1) * ((m : ℝ) - 3)))
          + cf s * cf s' * near' s s'
            * (m.factorial * (m * V + 3) / (((m : ℝ) - 1) * ((m : ℝ) - 2))) := by
    intro w hw h
    rw [hw]
    have := mul_le_mul_of_nonneg_left h hc
    have := mul_nonneg hc hB1
    linarith
  have usym : ∀ τ (a b : Fin m), u x τ a b = u x τ b a := fun τ a b => by unfold u; ring
  by_cases f1 : (s' : ℕ) = (s : ℕ)
  · obtain rfl : s' = s := Fin.ext f1
    refine fin 2 (by simp [near']) ?_
    have h := P4_diag h0 h2 hab
    rw [← hVdef] at h
    rw [mul_div_assoc', le_div_iff₀ hp12]
    have hm0 : (0 : ℝ) < m := by linarith
    refine le_of_mul_le_mul_left (a := (m : ℝ)) ?_ hm0
    have e : (m : ℝ) * ((∑ τ : Equiv.Perm (Fin m), u x τ s' (nx s') * u x τ s' (nx s'))
        * (((m : ℝ) - 1) * ((m : ℝ) - 2)))
        = (m.factorial * (2 * m * V + 6)) * ((m : ℝ) - 2) := by rw [← h]; ring
    rw [e]
    have : 0 ≤ (m.factorial : ℝ) * (2 * m * V + 6) := by positivity
    nlinarith
  by_cases f2 : (s' : ℕ) = (s : ℕ) + 1
  · have hn : nx s = s' := by rw [nx_of_lt hs]; exact Fin.ext f2.symm
    have hw : near' s s' = 1 := by simp [near', f2]; omega
    refine fin 1 hw ?_
    rw [one_mul, le_div_iff₀ hp12, hn]
    have hcs : nx s' ≠ s := by
      rw [nx_of_lt hs']; exact Fin.ne_of_val_ne (show (s' : ℕ) + 1 ≠ (s : ℕ) by omega)
    have h := P4_nbr h0 h2 (a := s') (b := s) (c := nx s') (hn ▸ hab.symm) hab'.symm hcs (by omega)
    rw [← hVdef] at h
    simp only [usym _ s' s] at h
    linarith
  by_cases f3 : (s' : ℕ) + 1 = (s : ℕ)
  · have hn : nx s' = s := by rw [nx_of_lt hs']; exact Fin.ext f3
    have hw : near' s s' = 1 := by simp [near', f3, f1, f2]
    refine fin 1 hw ?_
    rw [one_mul, le_div_iff₀ hp12, hn]
    have hcs : nx s ≠ s' := by
      rw [nx_of_lt hs]; exact Fin.ne_of_val_ne (show (s : ℕ) + 1 ≠ (s' : ℕ) by omega)
    have h := P4_nbr h0 h2 (a := s) (b := nx s) (c := s') hab (hn ▸ hab') hcs.symm (by omega)
    rw [← hVdef] at h
    simp only [usym _ s' s]
    linarith
  · have hw : near' s s' = 0 := by simp [near', f1, f2, f3]
    have hcb : s' ≠ nx s := by
      rw [nx_of_lt hs]; exact Fin.ne_of_val_ne (show (s' : ℕ) ≠ (s : ℕ) + 1 from f2)
    have hda : nx s' ≠ s := by
      rw [nx_of_lt hs']; exact Fin.ne_of_val_ne (show (s' : ℕ) + 1 ≠ (s : ℕ) from f3)
    have hdb : nx s' ≠ nx s := by
      rw [nx_of_lt hs', nx_of_lt hs]
      exact Fin.ne_of_val_ne (show (s' : ℕ) + 1 ≠ (s : ℕ) + 1 by omega)
    have h := P4_far_le' h0 h2 hab (Fin.ne_of_val_ne f1) hcb hda hdb hab' (by omega)
    rw [← hVdef] at h
    rw [hw]
    have h3 : ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s')
        ≤ 4 * m.factorial * (1 - V) / (((m : ℝ) - 1) * ((m : ℝ) - 3)) := by
      rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
      linarith
    have := mul_le_mul_of_nonneg_left h3 hc
    linarith

lemma sum_Qc_sq' {x : Fin m → ℝ} (h0 : ∑ j, x j = 0) (h2 : ∑ j, x j ^ 2 = 1) (hm : 6 ≤ m)
    (hV1 : ∑ j, x j ^ 4 ≤ 1) :
    ∑ τ, Qc x τ ^ 2 ≤ ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) - 1) / 6) ^ 2
          * (4 * m.factorial * (1 - ∑ j, x j ^ 4) / (((m : ℝ) - 1) * ((m : ℝ) - 3)))
        + 4 * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 1) * ((m : ℝ) ^ 2 + 1) / 30)
          * (m.factorial * (m * ∑ j, x j ^ 4 + 3) / (((m : ℝ) - 1) * ((m : ℝ) - 2))) := by
  have hM : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hV : 0 ≤ ∑ j, x j ^ 4 := Finset.sum_nonneg fun j _ => by positivity
  have hF : (0 : ℝ) ≤ m.factorial := Nat.cast_nonneg _
  rw [← sum_cf, ← sum_cf_sq]
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ, B1 = 4 * m.factorial * (1 - ∑ j, x j ^ 4)
    / (((m : ℝ) - 1) * ((m : ℝ) - 3)) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = m.factorial * (m * ∑ j, x j ^ 4 + 3)
    / (((m : ℝ) - 1) * ((m : ℝ) - 2)) := ⟨_, rfl⟩
  have hB2n : 0 ≤ B2 := by
    rw [hB2]; exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  have e : ∑ τ, Qc x τ ^ 2 = ∑ s : Fin m, ∑ s' : Fin m,
      cf s * cf s' * ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s') := by
    calc ∑ τ, Qc x τ ^ 2
        = ∑ τ : Equiv.Perm (Fin m), ∑ s : Fin m, ∑ s' : Fin m,
            cf s * cf s' * (u x τ s (nx s) * u x τ s' (nx s')) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          unfold Qc; rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring
      _ = ∑ s : Fin m, ∑ τ : Equiv.Perm (Fin m), ∑ s' : Fin m,
            cf s * cf s' * (u x τ s (nx s) * u x τ s' (nx s')) := Finset.sum_comm
      _ = ∑ s : Fin m, ∑ s' : Fin m, ∑ τ : Equiv.Perm (Fin m),
            cf s * cf s' * (u x τ s (nx s) * u x τ s' (nx s')) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  have t0 : ∑ s : Fin m, ∑ s' : Fin m,
      cf s * cf s' * ∑ τ : Equiv.Perm (Fin m), u x τ s (nx s) * u x τ s' (nx s')
      ≤ ∑ s : Fin m, ∑ s' : Fin m, (cf s * cf s' * B1 + cf s * cf s' * near' s s' * B2) := by
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => ?_
    rw [hB1, hB2]; exact pair_bound' h0 h2 hm hV1 s s'
  have t1 : ∑ s : Fin m, ∑ s' : Fin m, cf s * cf s' * B1 = (∑ s : Fin m, cf s) ^ 2 * B1 := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]
  have t2 : ∑ s : Fin m, ∑ s' : Fin m, cf s * cf s' * near' s s' * B2
      = (∑ s : Fin m, ∑ s' : Fin m, cf s * cf s' * near' s s') * B2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]
  rw [e, ← hB1, ← hB2]
  refine t0.trans ?_
  simp only [Finset.sum_add_distrib]
  rw [t1, t2]
  have := mul_le_mul_of_nonneg_right (sum_cf_near'_le (m := m)) hB2n
  linarith

/-- The conditional variance is concentrated, with a sharp constant. -/
lemma var_Q_sharp {x : Fin m → ℝ} {A : ℝ} (h0 : ∑ j, x j = 0) (h2 : ∑ j, x j ^ 2 = 1)
    (hA : ∀ j, |x j| ≤ A) (hm : 64 ≤ m) :
    ∑ τ, (3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ - 1) ^ 2
      ≤ (11 / 50 * A ^ 2 + 29 / 5 / m) * m.factorial := by
  have hM : (64 : ℝ) ≤ m := by exact_mod_cast hm
  have hm6 : 6 ≤ m := by omega
  clear hm
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hV0 : 0 ≤ ∑ j, x j ^ 4 := Finset.sum_nonneg fun j _ => by positivity
  have hx2 : ∀ j, x j ^ 2 ≤ A ^ 2 := fun j =>
    sq_le_sq' (abs_le.mp (hA j)).1 (abs_le.mp (hA j)).2
  have hx1 : ∀ j, x j ^ 2 ≤ 1 := fun j => by
    rw [← h2]; exact single_le_sum (f := fun j => x j ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
  have hVA : ∑ j, x j ^ 4 ≤ A ^ 2 := by
    calc ∑ j, x j ^ 4 ≤ ∑ j, A ^ 2 * x j ^ 2 := Finset.sum_le_sum fun j _ => by
          nlinarith [mul_nonneg (sub_nonneg.mpr (hx2 j)) (sq_nonneg (x j))]
      _ = A ^ 2 := by rw [← Finset.mul_sum, h2, mul_one]
  have hV1 : ∑ j, x j ^ 4 ≤ 1 := by
    rw [← h2]
    exact sum_le_sum fun j _ => by nlinarith [hx1 j, sq_nonneg (x j)]
  have c : ∑ _τ : Equiv.Perm (Fin m), (1 : ℝ) = m.factorial := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have e : ∑ τ, (3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ - 1) ^ 2
      = (3 / ((m : ℝ) * ((m : ℝ) + 1))) ^ 2 * ∑ τ, Qc x τ ^ 2
        - 2 * (3 / ((m : ℝ) * ((m : ℝ) + 1))) * ∑ τ, Qc x τ
        + ∑ _τ : Equiv.Perm (Fin m), (1 : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  have S1 := sum_Qc h0 h2 (by omega : 2 ≤ m)
  have S2 := sum_Qc_sq' h0 h2 hm6 hV1
  set V := ∑ j, x j ^ 4 with hV
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = m := ⟨_, rfl⟩
  rw [← hMdef] at hM e S1 S2 ⊢
  have n1 : M ≠ 0 := by linarith
  have n2 : M + 1 ≠ 0 := by linarith
  have n3 : M - 1 ≠ 0 := by linarith
  have n4 : M - 3 ≠ 0 := by linarith
  have n5 : M - 2 ≠ 0 := by linarith
  have S3 : (3 / (M * (M + 1))) ^ 2 * ∑ τ, Qc x τ ^ 2
      ≤ ((M - 1) * (1 - V) / (M - 3)
        + 6 / 5 * (M ^ 2 + 1) * (M * V + 3) / (M * (M + 1) * (M - 2))) * m.factorial := by
    refine (mul_le_mul_of_nonneg_left S2 (sq_nonneg _)).trans (le_of_eq ?_)
    fsr
  have eb : 2 * (3 / (M * (M + 1))) * (M * (M + 1) / 3 * m.factorial) = 2 * m.factorial := by
    fsr
  have b1 : (M - 1) * (1 - V) / (M - 3) ≤ 1 - V + 21 / 10 / M := by
    have h1 : (M - 1) * (1 - V) / (M - 3) = (1 - V) + 2 * (1 - V) / (M - 3) := by fsr
    have h3 : 2 * (1 - V) / (M - 3) ≤ 21 / 10 / M := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  have b2 : 6 / 5 * (M ^ 2 + 1) * (M * V + 3) / (M * (M + 1) * (M - 2))
      ≤ 61 / 50 * V + 37 / 10 / M := by
    have h1 : 6 / 5 * (M ^ 2 + 1) ≤ 61 / 50 * ((M + 1) * (M - 2)) := by nlinarith
    have h3 : 6 / 5 * (M ^ 2 + 1) * (M * V + 3) / (M * (M + 1) * (M - 2))
        ≤ 61 / 50 * ((M + 1) * (M - 2)) * (M * V + 3) / (M * (M + 1) * (M - 2)) := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) ?_
      exact mul_nonneg (by positivity) (by linarith)
    refine h3.trans ?_
    have h4 : 61 / 50 * ((M + 1) * (M - 2)) * (M * V + 3) / (M * (M + 1) * (M - 2))
        = 61 / 50 * V + 183 / 50 / M := by fsr
    rw [h4]
    have : 183 / 50 / M ≤ 37 / 10 / M := div_le_div_of_nonneg_right (by norm_num) (by linarith)
    linarith
  have b3 := mul_le_mul_of_nonneg_right (add_le_add b1 b2) hF.le
  have b4 : 29 / 5 / M = 21 / 10 / M + 37 / 10 / M := by ring
  have b5 := mul_le_mul_of_nonneg_right hVA hF.le
  rw [e, S1, eb, c, b4]
  linarith

/-- The swap bound with the sharp variance, before `η` is chosen. -/
theorem main_sharp {x : Fin m → ℝ} {A ℓ η : ℝ} (hm : 64 ≤ m) (h0 : ∑ j, x j = 0)
    (h2 : ∑ j, x j ^ 2 = 1) (hA : ∀ j, |x j| ≤ A) (hℓ : 0 ≤ ℓ) (hη : 0 < η)
    (I : ℝ → ℝ) (hI1 : ∀ y, |y| < ℓ → I y = 1) (hI0 : ∀ y, ¬ |y| < ℓ → I y = 0) :
    (1 - η) * avgPerm (fun σ => I (lin x (wt σ)))
      ≤ 3 * (1 + 1 / m) * avgPerm (fun σ => |lin x (wt σ)|) * (ℓ + 2 * A / (m + 1))
        + (11 / 50 * A ^ 2 + 29 / 5 / m) / (4 * η) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA ⟨0, by omega⟩)
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have eI : avgPerm (fun σ => I (lin x (wt σ))) = (∑ τ, I (Yv x τ)) / m.factorial :=
    congrArg (· / (m.factorial : ℝ)) (sum_lin x I)
  have eY : avgPerm (fun σ => |lin x (wt σ)|) = (∑ τ, |Yv x τ|) / m.factorial :=
    congrArg (· / (m.factorial : ℝ)) (sum_lin x fun y => |y|)
  have st1 := step1 hA hℓ hA0 (by omega : 1 ≤ m) I hI1 hI0
  have st2 := step2 hη I hI1 hI0 (Yv x) (fun τ => 3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ)
  have st3 := var_Q_sharp h0 h2 hA hm
  have st4 : (∑ τ, (3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ - 1) ^ 2) / (4 * η)
      ≤ (11 / 50 * A ^ 2 + 29 / 5 / m) * m.factorial / (4 * η) :=
    div_le_div_of_nonneg_right st3 (by positivity)
  have H : (1 - η) * ∑ τ, I (Yv x τ)
      ≤ 3 * (1 + 1 / (m : ℝ)) * (ℓ + 2 * A / (m + 1)) * ∑ τ, |Yv x τ|
        + (11 / 50 * A ^ 2 + 29 / 5 / m) * m.factorial / (4 * η) := by
    linarith
  have H2 := div_le_div_of_nonneg_right H hF.le
  rw [div_aux _ _ _ _ _ hF.ne' hη.ne', mul_div_assoc] at H2
  rw [eI, eY]
  linarith

end Shepp.Swap
