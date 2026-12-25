import Shepp.Ceiling.SharpPair
import Shepp.Ceiling.SharpTail

/-!
# The conditional variance of the swap, split into two parts

`3 / (m (m + 1)) * Qc = 1 + qv + nv`, where `qv` is a linear statistic of the squares and `nv` comes from
the products of neighbours. Both have mean `0`. The second moments are at most `A² / 5` and `5 / (4 m)`,
and `qv` has a Gaussian lower tail.
-/

open MeasureTheory Finset

namespace Shepp.Swap

variable {m : ℕ}

local macro "fsr" : tactic => `(tactic| first | (field_simp; ring) | field_simp)

/-- The weight of the square at place `t`. -/
noncomputable def av (t : Fin m) : ℝ :=
  3 / ((m : ℝ) * ((m : ℝ) + 1)) * (2 * ((t : ℕ) : ℝ) * ((m : ℝ) - 1 - ((t : ℕ) : ℝ)) + ((m : ℝ) - 1))

/-- The centred statistic of the squares. -/
noncomputable def qv (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : ℝ :=
  ∑ t, av t * x (τ t) ^ 2 - (1 - 1 / (m : ℝ))

/-- The rest. -/
noncomputable def nv (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : ℝ :=
  3 / ((m : ℝ) * ((m : ℝ) + 1)) * Qc x τ - 1 - qv x τ

lemma sum_center : ∑ t : Fin m, ((m : ℝ) - 1 - 2 * ((t : ℕ) : ℝ)) = 0 := by
  have h := sum_cf_diff (m := m) fun _ => 1
  simp only [sub_self, mul_zero, sum_const_zero, mul_one] at h
  exact h.symm

lemma av_eq (t : Fin m) : av t = 3 / ((m : ℝ) * ((m : ℝ) + 1))
    * (2 * cf t - ((m : ℝ) - 1 - 2 * ((t : ℕ) : ℝ))) := by
  unfold av cf; ring

lemma sum_av (hm : 1 ≤ m) : ∑ t : Fin m, av t = (m : ℝ) - 1 := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [av_eq]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_cf, sum_center]
  fsr

lemma av_nonneg (t : Fin m) : 0 ≤ av t := by
  have h1 : ((t : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast t.2
  have h0 : (0 : ℝ) ≤ ((t : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold av
  have : 0 ≤ 2 * ((t : ℕ) : ℝ) * ((m : ℝ) - 1 - ((t : ℕ) : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  exact mul_nonneg (by positivity) (by linarith)

lemma av_le (t : Fin m) : av t ≤ 3 / 2 := by
  have h1 : ((t : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast t.2
  have h0 : (0 : ℝ) ≤ ((t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM : (0 : ℝ) < m := by linarith
  unfold av
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * ((t : ℕ) : ℝ) - ((m : ℝ) - 1))]

lemma sum_av_sq (hm : 1 ≤ m) : ∑ t : Fin m, (av t - ((m : ℝ) - 1) / m) ^ 2 ≤ ((m : ℝ) - 1) / 5 := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h3 : ∀ (M : ℝ) (k : ℕ), ∑ s ∈ range k, (2 * (s : ℝ) * (M - 1 - s) + (M - 1)) ^ 2
      = k * (20 * M ^ 2 * k ^ 2 - 5 * M ^ 2 - 30 * M * k ^ 3 + 12 * k ^ 4 + 3) / 15 := by
    intro M k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  have h4 : ∑ t : Fin m, av t ^ 2 = 3 * ((m : ℝ) - 1) * (2 * (m : ℝ) ^ 2 - 3) / (5 * m * (m + 1)) := by
    unfold av
    simp only [mul_pow]
    rw [← mul_sum, Fin.sum_univ_eq_sum_range
      (fun s : ℕ => (2 * (s : ℝ) * ((m : ℝ) - 1 - s) + ((m : ℝ) - 1)) ^ 2) m, h3]
    fsr
  have h5 : ∑ t : Fin m, (av t - ((m : ℝ) - 1) / m) ^ 2
      = ∑ t : Fin m, av t ^ 2 - ((m : ℝ) - 1) ^ 2 / m := by
    have e : ∀ t : Fin m, (av t - ((m : ℝ) - 1) / m) ^ 2
        = av t ^ 2 - 2 * (((m : ℝ) - 1) / m) * av t + (((m : ℝ) - 1) / m) ^ 2 := fun t => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_av hm, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    fsr
  rw [h5, h4]
  have e : 3 * ((m : ℝ) - 1) * (2 * (m : ℝ) ^ 2 - 3) / (5 * m * (m + 1)) - ((m : ℝ) - 1) ^ 2 / m
      = ((m : ℝ) - 1) / 5 * (((m : ℝ) ^ 2 - 4) / (m * (m + 1))) := by fsr
  rw [e]
  refine mul_le_of_le_one_right (by linarith) ?_
  rw [div_le_one (by positivity)]
  nlinarith

section

variable {x : Fin m → ℝ} (h0 : ∑ j, x j = 0) (h2 : ∑ j, x j ^ 2 = 1)

lemma sum_perm_one : ∑ _τ : Equiv.Perm (Fin m), (1 : ℝ) = m.factorial := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]

include h2 in
lemma qv_eq (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    qv x τ = ∑ t, (av t - ((m : ℝ) - 1) / m) * x (τ t) ^ 2 := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have e2 : ∑ b, x (τ b) ^ 2 = 1 := (Equiv.sum_comp τ (fun j => x j ^ 2)).trans h2
  simp only [sub_mul, sum_sub_distrib]
  rw [← mul_sum, e2, qv]
  fsr

include h2 in
lemma qv_second {A : ℝ} (hA : ∀ j, |x j| ≤ A) (hm : 2 ≤ m) :
    ∑ τ, qv x τ ^ 2 ≤ m.factorial * (A ^ 2 / 5) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h := lin_var hm (fun j => x j ^ 2) (fun t => av t - ((m : ℝ) - 1) / m) (by
    rw [sum_sub_distrib, sum_av (by omega), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (m : ℝ) ≠ 0 := by linarith
    fsr)
  simp only [← qv_eq h2 (by omega : 1 ≤ m)] at h
  have hx2 : ∀ j, x j ^ 2 ≤ A ^ 2 := fun j =>
    sq_le_sq' (abs_le.mp (hA j)).1 (abs_le.mp (hA j)).2
  have hVA : ∑ j, (x j ^ 2) ^ 2 ≤ A ^ 2 := by
    calc ∑ j, (x j ^ 2) ^ 2 ≤ ∑ j, A ^ 2 * x j ^ 2 := sum_le_sum fun j _ => by
          nlinarith [mul_nonneg (sub_nonneg.mpr (hx2 j)) (sq_nonneg (x j))]
      _ = A ^ 2 := by rw [← mul_sum, h2, mul_one]
  have h3 := sum_av_sq (m := m) (by omega)
  have h4 : (∑ t : Fin m, (av t - ((m : ℝ) - 1) / m) ^ 2) * ∑ j, (x j ^ 2) ^ 2
      ≤ ((m : ℝ) - 1) / 5 * A ^ 2 :=
    mul_le_mul h3 hVA (sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
  refine le_of_mul_le_mul_left (a := (m : ℝ) - 1) ?_ (by linarith)
  refine h.trans ((mul_le_mul_of_nonneg_left h4 hF.le).trans (le_of_eq (by ring)))

include h2 in
lemma qv_mean (hm : 1 ≤ m) : ∑ τ, qv x τ = 0 := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [qv_eq h2 hm]
  rw [sum_comm]
  have h : ∀ t : Fin m, ∑ τ : Equiv.Perm (Fin m), (av t - ((m : ℝ) - 1) / m) * x (τ t) ^ 2
      = (av t - ((m : ℝ) - 1) / m) * (m.factorial / m) := by
    intro t
    rw [← mul_sum]
    congr 1
    rw [eq_div_iff hM.ne', mul_comm, sum_perm_apply (fun j => x j ^ 2) t, h2, mul_one]
  rw [sum_congr rfl fun t _ => h t, ← sum_mul, sum_sub_distrib, sum_av hm, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  fsr

include h2 in
lemma qv_bounds (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    -(1 - 1 / (m : ℝ)) ≤ qv x τ ∧ qv x τ ≤ 1 / 2 + 1 / (m : ℝ) := by
  have e2 : ∑ b, x (τ b) ^ 2 = 1 := (Equiv.sum_comp τ (fun j => x j ^ 2)).trans h2
  have h1 : 0 ≤ ∑ t, av t * x (τ t) ^ 2 :=
    sum_nonneg fun t _ => mul_nonneg (av_nonneg t) (sq_nonneg _)
  have h3 : ∑ t, av t * x (τ t) ^ 2 ≤ 3 / 2 := by
    calc _ ≤ ∑ t, 3 / 2 * x (τ t) ^ 2 :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (av_le t) (sq_nonneg _)
      _ = 3 / 2 := by rw [← mul_sum, e2, mul_one]
  unfold qv
  constructor <;> linarith

include h2 in
/-- The Gaussian lower tail of `qv`. -/
lemma qv_tail {A t : ℝ} (hA0 : 0 < A) (hA : ∀ j, |x j| ≤ A) (hm : 1 ≤ m) (ht : 0 ≤ t) :
    ∑ τ, (if qv x τ < -t then (1 : ℝ) else 0) ≤ m.factorial * Real.exp (-(8 / 9 * t ^ 2 / A ^ 2)) := by
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hx2 : ∀ j, x j ^ 2 ≤ A ^ 2 := fun j =>
    sq_le_sq' (abs_le.mp (hA j)).1 (abs_le.mp (hA j)).2
  have hVA : ∑ j, (x j ^ 2) ^ 2 ≤ A ^ 2 := by
    calc ∑ j, (x j ^ 2) ^ 2 ≤ ∑ j, A ^ 2 * x j ^ 2 := sum_le_sum fun j _ => by
          nlinarith [mul_nonneg (sub_nonneg.mpr (hx2 j)) (sq_nonneg (x j))]
      _ = A ^ 2 := by rw [← mul_sum, h2, mul_one]
  set lam := 16 / 9 * t / A ^ 2 with hlam
  have hl : 0 ≤ lam := by positivity
  have h := Sharp.exp_moment_le hm av (fun i => x i ^ 2) (R := 3 / 2) (by norm_num) av_nonneg av_le
    (fun i => sq_nonneg _) hl
  have e : ∀ σ : Equiv.Perm (Fin m), ∑ i, x i ^ 2 * (av (σ i) - (∑ k : Fin m, av k) / m) = qv x σ⁻¹ := by
    intro σ
    rw [qv_eq h2 hm, sum_av hm, ← Equiv.sum_comp σ (fun t => (av t - ((m : ℝ) - 1) / m) * x (σ⁻¹ t) ^ 2)]
    refine sum_congr rfl fun i _ => ?_
    have hj : σ⁻¹ (σ i) = i := by simp
    rw [hj]; ring
  simp only [e] at h
  unfold avgPerm at h
  have e3 : ∑ σ : Equiv.Perm (Fin m), Real.exp (-lam * qv x σ⁻¹) = ∑ τ, Real.exp (-lam * qv x τ) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) (fun τ => Real.exp (-lam * qv x τ))
  rw [e3, div_le_iff₀ hF] at h
  have h4 : ∀ τ, (if qv x τ < -t then (1 : ℝ) else 0)
      ≤ Real.exp (-lam * t) * Real.exp (-lam * qv x τ) := by
    intro τ
    rw [← Real.exp_add]
    split_ifs with hq
    · refine Real.one_le_exp ?_
      nlinarith
    · exact (Real.exp_pos _).le
  refine (sum_le_sum fun τ _ => h4 τ).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hF.le
  have h5 : (3 / 2 : ℝ) ^ 2 * lam ^ 2 / 8 * ∑ i, (x i ^ 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 * lam ^ 2 / 8 * A ^ 2 := by
    gcongr
  have h6 : -lam * t + (3 / 2 : ℝ) ^ 2 * lam ^ 2 / 8 * A ^ 2 = -(8 / 9 * t ^ 2 / A ^ 2) := by
    rw [hlam]; fsr
  linarith

include h2 in
lemma nv_eq (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    nv x τ + 1 / m = -(6 / ((m : ℝ) * ((m : ℝ) + 1)))
      * ∑ s, cf s * (x (τ s) * x (τ (nx s))) := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := sum_cf_diff (m := m) fun t => x (τ t) ^ 2
  have h3 : Qc x τ = ∑ t : Fin m, (2 * cf t - ((m : ℝ) - 1 - 2 * ((t : ℕ) : ℝ))) * x (τ t) ^ 2
      - 2 * ∑ s, cf s * (x (τ s) * x (τ (nx s))) := by
    have e : ∀ s : Fin m, cf s * u x τ s (nx s) = 2 * (cf s * x (τ s) ^ 2)
        - cf s * (x (τ s) ^ 2 - x (τ (nx s)) ^ 2) - 2 * (cf s * (x (τ s) * x (τ (nx s)))) := by
      intro s; unfold u; ring
    unfold Qc
    simp only [e, sum_sub_distrib, ← mul_sum]
    rw [h1]
    simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  have h4 : ∑ t, av t * x (τ t) ^ 2 = 3 / ((m : ℝ) * ((m : ℝ) + 1))
      * ∑ t : Fin m, (2 * cf t - ((m : ℝ) - 1 - 2 * ((t : ℕ) : ℝ))) * x (τ t) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by rw [av_eq]; ring
  unfold nv qv
  rw [h4, h3]
  ring

lemma sum_erase2 (z : Fin m → ℝ) {a b : Fin m} (hab : a ≠ b) :
    ∑ c ∈ (univ.erase a).erase b, z c = ∑ c, z c - z a - z b := by
  rw [← add_sum_erase univ z (mem_univ a),
    ← add_sum_erase (univ.erase a) z (mem_erase.2 ⟨hab.symm, mem_univ b⟩)]
  ring

lemma card_erase2 (hm : 2 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    ((#((univ.erase a).erase b) : ℕ) : ℝ) = (m : ℝ) - 2 := by
  rw [card_erase_of_mem (by simp [hab.symm]), card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, show m - 1 - 1 = m - 2 by omega, Nat.cast_sub hm]
  norm_num

include h0 h2

lemma nD0 {a b : Fin m} (hab : a ≠ b) :
    (m : ℝ) * (((m : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin m),
        (x (τ a) * x (τ b)) * (x (τ a) * x (τ b))) = m.factorial * (1 - ∑ j, x j ^ 4) := by
  have h := pair2 x (fun y z => (y * z) * (y * z)) hab
  refine h.trans ?_
  congr 1
  have e : ∀ i j, (x i * x j) * (x i * x j) = x i ^ 2 * x j ^ 2 := fun i j => by ring
  have e' : ∀ i, x i ^ 2 * x i ^ 2 = x i ^ 4 := fun i => by ring
  simp only [e, ← mul_sum, h2, mul_one, e']

lemma nD1 (hm : 2 ≤ m) {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((m : ℝ) - 2) * ((m : ℝ) * (((m : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin m),
        (x (τ a) * x (τ b)) * (x (τ b) * x (τ c)))) = -(m.factorial * (1 - 2 * ∑ j, x j ^ 4)) := by
  have h1 : ((m : ℝ) - 2) * ∑ τ : Equiv.Perm (Fin m), (x (τ a) * x (τ b)) * (x (τ b) * x (τ c))
      = ∑ τ : Equiv.Perm (Fin m), (x (τ a) * x (τ b) ^ 2) * (-x (τ a) - x (τ b)) := by
    rw [← card_erase2 hm hab, ← nsmul_eq_mul, ← sum_const]
    have hS : ∀ d ∈ (univ.erase a).erase b,
        ∑ τ : Equiv.Perm (Fin m), (x (τ a) * x (τ b)) * (x (τ b) * x (τ c))
        = ∑ τ : Equiv.Perm (Fin m), (x (τ a) * x (τ b)) * (x (τ b) * x (τ d)) := by
      intro d hd
      exact inv3 x (fun y z w => (y * z) * (z * w)) hab (ne_of_mem_erase (mem_of_mem_erase hd)).symm
        (ne_of_mem_erase hd).symm hab hac hbc
    rw [sum_congr rfl hS, sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    have e0 : ∑ b, x (τ b) = 0 := (Equiv.sum_comp τ x).trans h0
    have e1 := sum_erase2 (fun c => x (τ c)) hab
    simp only [← mul_sum]
    rw [e1, e0]; ring
  have h := pair2 x (fun y z => (y * z ^ 2) * (-y - z)) hab
  have h3 : ∑ i, ∑ j, (x i * x j ^ 2) * (-x i - x j) - ∑ i, (x i * x i ^ 2) * (-x i - x i)
      = -(1 - 2 * ∑ j, x j ^ 4) := by
    have e : ∀ i j, (x i * x j ^ 2) * (-x i - x j) = -(x i ^ 2 * x j ^ 2) - x i * x j ^ 3 :=
      fun i j => by ring
    have e' : ∀ i, (x i * x i ^ 2) * (-x i - x i) = -2 * x i ^ 4 := fun i => by ring
    simp only [e']
    simp only [e, sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← sum_mul, h0, h2]
    ring
  rw [h3, ← h1] at h
  linarith

lemma nD2 (hm : 4 ≤ m) {a b c d : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ((m : ℝ) - 3) * (((m : ℝ) - 2) * ((m : ℝ) * (((m : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin m),
        (x (τ a) * x (τ b)) * (x (τ c) * x (τ d))))) = m.factorial * (3 - 6 * ∑ j, x j ^ 4) := by
  set P := ∑ τ : Equiv.Perm (Fin m), (x (τ a) * x (τ b)) * (x (τ c) * x (τ d)) with hP
  set S := (univ.erase a).erase b with hS
  have hcard : ∀ e ∈ S, ((#(S.erase e) : ℕ) : ℝ) = (m : ℝ) - 3 := by
    intro e he
    have h1 := card_erase2 (by omega) hab (m := m)
    rw [← hS] at h1
    have h3 : 1 ≤ #S := card_pos.2 ⟨e, he⟩
    rw [card_erase_of_mem he, Nat.cast_sub h3, h1]; norm_num; ring
  have hS' : ∀ e ∈ S, a ≠ e ∧ b ≠ e := fun e he =>
    ⟨(ne_of_mem_erase (mem_of_mem_erase he)).symm, (ne_of_mem_erase he).symm⟩
  have h1 : ((m : ℝ) - 2) * (((m : ℝ) - 3) * P)
      = ∑ e ∈ S, ∑ f ∈ S.erase e,
          ∑ τ : Equiv.Perm (Fin m), (x (τ a) * x (τ b)) * (x (τ e) * x (τ f)) := by
    rw [← card_erase2 (by omega) hab, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    rw [← hcard e he, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun f hf => ?_
    exact inv4 x (fun y z w v => (y * z) * (w * v)) hab (hS' e he).1 (hS' e he).2
      (hS' f (mem_of_mem_erase hf)).1 (hS' f (mem_of_mem_erase hf)).2 (ne_of_mem_erase hf).symm
      hab hac hbc had hbd hcd
  have h3 : ∑ e ∈ S, ∑ f ∈ S.erase e,
          ∑ τ : Equiv.Perm (Fin m), (x (τ a) * x (τ b)) * (x (τ e) * x (τ f))
      = ∑ τ : Equiv.Perm (Fin m), (x (τ a) * x (τ b))
          * ((x (τ a) + x (τ b)) ^ 2 - (1 - x (τ a) ^ 2 - x (τ b) ^ 2)) := by
    rw [sum_congr rfl fun e _ => sum_comm, sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    simp only [← mul_sum]
    congr 1
    have e0 : ∑ b, x (τ b) = 0 := (Equiv.sum_comp τ x).trans h0
    have e2 : ∑ b, x (τ b) ^ 2 = 1 := (Equiv.sum_comp τ (fun j => x j ^ 2)).trans h2
    have s1 := sum_erase2 (fun c => x (τ c)) hab
    have s2 := sum_erase2 (fun c => x (τ c) ^ 2) hab
    rw [← hS] at s1 s2
    have h4 : ∀ e ∈ S, x (τ e) * ∑ f ∈ S.erase e, x (τ f)
        = x (τ e) * ∑ f ∈ S, x (τ f) - x (τ e) ^ 2 := by
      intro e he
      rw [← add_sum_erase S (fun f => x (τ f)) he]; ring
    rw [sum_congr rfl h4, sum_sub_distrib, ← sum_mul, s1, s2, e0, e2]
    ring
  have h := pair2 x (fun y z => (y * z) * ((y + z) ^ 2 - (1 - y ^ 2 - z ^ 2))) hab
  have h5 : ∑ i, ∑ j, (x i * x j) * ((x i + x j) ^ 2 - (1 - x i ^ 2 - x j ^ 2))
      - ∑ i, (x i * x i) * ((x i + x i) ^ 2 - (1 - x i ^ 2 - x i ^ 2)) = 3 - 6 * ∑ j, x j ^ 4 := by
    have e : ∀ i j, (x i * x j) * ((x i + x j) ^ 2 - (1 - x i ^ 2 - x j ^ 2))
        = 2 * x i ^ 3 * x j + 2 * x i * x j ^ 3 + 2 * x i ^ 2 * x j ^ 2 - x i * x j :=
      fun i j => by ring
    have e' : ∀ i, (x i * x i) * ((x i + x i) ^ 2 - (1 - x i ^ 2 - x i ^ 2))
        = 6 * x i ^ 4 - x i ^ 2 := fun i => by ring
    simp only [e']
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, h0, h2]
    ring
  rw [h5, ← h3, ← h1] at h
  linarith

lemma nv_second (hm : 64 ≤ m) (hV : ∑ j, x j ^ 4 ≤ 1 / 2) :
    ∑ τ, nv x τ ^ 2 ≤ m.factorial * (5 / 4 / m) := by
  have hM : (64 : ℝ) ≤ m := by exact_mod_cast hm
  have hm4 : 4 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  clear hm
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hV0 : 0 ≤ ∑ j, x j ^ 4 := sum_nonneg fun j _ => by positivity
  -- the mean
  have hmean : ∑ τ, nv x τ = 0 := by
    unfold nv
    rw [sum_sub_distrib, sum_sub_distrib, qv_mean h2 hm1, ← mul_sum, sum_Qc h0 h2 (by omega),
      sum_perm_one]
    fsr
  have h1 : ∑ τ, nv x τ ^ 2 ≤ ∑ τ, (nv x τ + 1 / m) ^ 2 := by
    have e : ∀ τ, (nv x τ + 1 / m) ^ 2 = nv x τ ^ 2 + 2 / m * nv x τ + (1 / m) ^ 2 := fun τ => by ring
    simp only [e, sum_add_distrib, ← mul_sum, hmean]
    have : 0 ≤ ∑ _τ : Equiv.Perm (Fin m), (1 / (m : ℝ)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  refine h1.trans ?_
  simp only [nv_eq h2 hm1, mul_pow, neg_sq]
  rw [← mul_sum]
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → Fin m, ∀ i, ((p i : Fin m) : ℕ) = i :=
    ⟨fun i => ⟨i, by omega⟩, fun i => rfl⟩
  have ne : ∀ i j : Fin 4, (i : ℕ) ≠ j → p i ≠ p j := fun i j h =>
    Fin.ne_of_val_ne (by rw [hp, hp]; exact h)
  have n01 := ne 0 1 (by decide)
  have n02 := ne 0 2 (by decide)
  have n12 := ne 1 2 (by decide)
  have n03 := ne 0 3 (by decide)
  have n13 := ne 1 3 (by decide)
  have n23 := ne 2 3 (by decide)
  have g0 := nD0 h0 h2 n01
  have g1 := nD1 h0 h2 (by omega) n01 n02 n12
  have g2 := nD2 h0 h2 hm4 n01 n02 n12 n03 n13 n23
  set D0 := ∑ τ : Equiv.Perm (Fin m), (x (τ (p 0)) * x (τ (p 1))) * (x (τ (p 0)) * x (τ (p 1)))
  set D1 := ∑ τ : Equiv.Perm (Fin m), (x (τ (p 0)) * x (τ (p 1))) * (x (τ (p 1)) * x (τ (p 2)))
  set D2 := ∑ τ : Equiv.Perm (Fin m), (x (τ (p 0)) * x (τ (p 1))) * (x (τ (p 2)) * x (τ (p 3)))
  have q0 : (0 : ℝ) < m := by linarith
  have q1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have q2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have q3 : (0 : ℝ) < (m : ℝ) - 3 := by linarith
  have hst := pairstat x (fun y z => y * z) cf (fun s hs => cf_of_not_lt hs)
    (D0 := D0) (D1 := D1) (D2 := D2) (fun a b hab => by
      have h := nD0 h0 h2 hab
      rw [← g0] at h
      exact mul_left_cancel₀ q1.ne' (mul_left_cancel₀ q0.ne' h))
    (fun a b c hab hac hbc => inv3 x (fun y z w => (y * z) * (z * w)) n01 n02 n12 hab hac hbc)
    (fun a b c d hab hac hbc had hbd hcd => inv4 x (fun y z w v => (y * z) * (w * v)) n01 n02 n12
      n03 n13 n23 hab hac hbc had hbd hcd)
  rw [hst]
  have b0 : D0 ≤ m.factorial / (m * ((m : ℝ) - 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have : (m.factorial : ℝ) * (1 - ∑ j, x j ^ 4) ≤ m.factorial :=
      mul_le_of_le_one_right hF.le (by linarith)
    linarith
  have b1 : D1 ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    have : 0 < ((m : ℝ) - 2) * ((m : ℝ) * (((m : ℝ) - 1) * D1)) := by positivity
    rw [g1] at this
    have : 0 ≤ (m.factorial : ℝ) * (1 - 2 * ∑ j, x j ^ 4) := mul_nonneg hF.le (by linarith)
    linarith
  have b2 : D2 ≤ 3 * m.factorial / (m * ((m : ℝ) - 1) * (((m : ℝ) - 2) * ((m : ℝ) - 3))) := by
    rw [le_div_iff₀ (by positivity)]
    have : (m.factorial : ℝ) * (3 - 6 * ∑ j, x j ^ 4) ≤ m.factorial * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) hF.le
    linarith
  have b2' : 0 ≤ D2 := by
    by_contra hc
    rw [not_le] at hc
    have h3 : ((m : ℝ) - 3) * (((m : ℝ) - 2) * ((m : ℝ) * (((m : ℝ) - 1) * D2))) < 0 :=
      mul_neg_of_pos_of_neg q3 (mul_neg_of_pos_of_neg q2 (mul_neg_of_pos_of_neg q0
        (mul_neg_of_pos_of_neg q1 hc)))
    rw [g2] at h3
    have : 0 ≤ (m.factorial : ℝ) * (3 - 6 * ∑ j, x j ^ 4) := mul_nonneg hF.le (by linarith)
    linarith
  have s0 : 0 ≤ ∑ s : Fin m, cf s ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have s1 : 0 ≤ ∑ s : Fin m, cf s * cf (nx s) :=
    sum_nonneg fun s _ => mul_nonneg (cf_nonneg _) (cf_nonneg _)
  have t1 : D0 * ∑ s : Fin m, cf s ^ 2 + 2 * D1 * ∑ s : Fin m, cf s * cf (nx s)
        + D2 * ((∑ s : Fin m, cf s) ^ 2 - ∑ s : Fin m, cf s ^ 2 - 2 * ∑ s : Fin m, cf s * cf (nx s))
      ≤ m.factorial / (m * ((m : ℝ) - 1)) * ∑ s : Fin m, cf s ^ 2
        + 3 * m.factorial / (m * ((m : ℝ) - 1) * (((m : ℝ) - 2) * ((m : ℝ) - 3)))
          * (∑ s : Fin m, cf s) ^ 2 := by
    have r0 := mul_le_mul_of_nonneg_right b0 s0
    have r1 := mul_nonneg (neg_nonneg.2 b1) s1
    have r2 := mul_le_mul_of_nonneg_right b2 (sq_nonneg (∑ s : Fin m, cf s))
    have r3 := mul_nonneg b2' s0
    have r4 := mul_nonneg b2' s1
    linarith
  refine (mul_le_mul_of_nonneg_left t1 (sq_nonneg _)).trans ?_
  rw [sum_cf, sum_cf_sq]
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = m := ⟨_, rfl⟩
  rw [← hMdef] at hM q0 q1 q2 q3 ⊢
  have e : (6 / (M * (M + 1))) ^ 2 * (m.factorial / (M * (M - 1)) * (M * (M - 1) * (M + 1) * (M ^ 2 + 1) / 30)
        + 3 * m.factorial / (M * (M - 1) * ((M - 2) * (M - 3))) * (M * (M + 1) * (M - 1) / 6) ^ 2)
      = m.factorial * (6 / 5 * (M ^ 2 + 1) / (M ^ 2 * (M + 1)) + 3 * (M - 1) / (M * ((M - 2) * (M - 3)))) := by
    have n1 := q0.ne'
    have n2 : M + 1 ≠ 0 := by positivity
    have n3 := q1.ne'
    have n4 := q2.ne'
    have n5 := q3.ne'
    field_simp
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hF.le
  have c1 : 6 / 5 * (M ^ 2 + 1) / (M ^ 2 * (M + 1)) ≤ 6 / 5 / M := by
    rw [div_le_div_iff₀ (by positivity) q0]; nlinarith
  have c2 : 3 * (M - 1) / (M * ((M - 2) * (M - 3))) ≤ 1 / 20 / M := by
    rw [div_le_div_iff₀ (by positivity) q0]
    have : 60 * (M - 1) ≤ (M - 2) * (M - 3) := by nlinarith
    nlinarith
  have c3 : 5 / 4 / M = 6 / 5 / M + 1 / 20 / M := by ring
  rw [c3]
  linarith

end

end Shepp.Swap
