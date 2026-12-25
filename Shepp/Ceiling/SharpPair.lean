import Shepp.Ceiling.ExplicitVar

/-!
# Second moments of statistics of neighbouring entries in a random order
-/

open MeasureTheory Finset

namespace Shepp.Swap

variable {m : ℕ}

local macro "fsr" : tactic => `(tactic| first | (field_simp; ring) | field_simp)

/-- A function of the entries at `k` different places has a mean that does not depend on the places. -/
theorem inv_emb {k : ℕ} (x : Fin m → ℝ) (Φ : (Fin k → ℝ) → ℝ) (p q : Fin k ↪ Fin m) :
    ∑ τ : Equiv.Perm (Fin m), Φ (fun i => x (τ (q i)))
      = ∑ τ : Equiv.Perm (Fin m), Φ (fun i => x (τ (p i))) := by
  have := Equiv.Perm.isMultiplyPretransitive (Fin m) k
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin m)) p q
  rw [← sum_mul_right (fun τ => Φ (fun i => x (τ (p i)))) g]
  refine sum_congr rfl fun τ _ => ?_
  congr 1
  funext i
  rw [← hg]
  rfl

theorem inv3 (x : Fin m → ℝ) (Φ : ℝ → ℝ → ℝ → ℝ) {a b c a' b' c' : Fin m} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∑ τ : Equiv.Perm (Fin m), Φ (x (τ a')) (x (τ b')) (x (τ c'))
      = ∑ τ : Equiv.Perm (Fin m), Φ (x (τ a)) (x (τ b)) (x (τ c)) :=
  inv_emb x (fun z => Φ (z 0) (z 1) (z 2))
    ⟨![a, b, c], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
    ⟨![a', b', c'], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩

theorem inv4 (x : Fin m → ℝ) (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) {a b c d a' b' c' d' : Fin m} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) (hab' : a' ≠ b')
    (hac' : a' ≠ c') (hbc' : b' ≠ c') (had' : a' ≠ d') (hbd' : b' ≠ d') (hcd' : c' ≠ d') :
    ∑ τ : Equiv.Perm (Fin m), Φ (x (τ a')) (x (τ b')) (x (τ c')) (x (τ d'))
      = ∑ τ : Equiv.Perm (Fin m), Φ (x (τ a)) (x (τ b)) (x (τ c)) (x (τ d)) :=
  inv_emb x (fun z => Φ (z 0) (z 1) (z 2) (z 3))
    ⟨![a, b, c, d], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
    ⟨![a', b', c', d'], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The mean of a function of two entries. -/
theorem pair2 (x : Fin m → ℝ) (f : ℝ → ℝ → ℝ) {a b : Fin m} (hab : a ≠ b) :
    (m : ℝ) * (((m : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin m), f (x (τ a)) (x (τ b)))
      = m.factorial * (∑ i, ∑ j, f (x i) (x j) - ∑ i, f (x i) (x i)) := by
  have hm1 : 1 ≤ m := by have := a.2; omega
  have inv : ∀ b' ∈ univ.erase a,
      ∑ τ : Equiv.Perm (Fin m), f (x (τ a)) (x (τ b'))
        = ∑ τ : Equiv.Perm (Fin m), f (x (τ a)) (x (τ b)) := by
    intro b' hb'
    obtain ⟨σ, h1, h2⟩ := Coupling.exists_perm hab (ne_of_mem_erase hb').symm
    rw [← sum_mul_right (fun τ => f (x (τ a)) (x (τ b))) σ]
    refine sum_congr rfl fun τ _ => ?_
    simp only [Equiv.Perm.mul_apply, h1, h2]
  have h1 : ∑ b' : Fin m, ∑ τ : Equiv.Perm (Fin m), f (x (τ a)) (x (τ b'))
      = ∑ τ : Equiv.Perm (Fin m), ∑ j, f (x (τ a)) (x j) := by
    rw [sum_comm]
    exact sum_congr rfl fun τ _ => Equiv.sum_comp τ fun j => f (x (τ a)) (x j)
  rw [← add_sum_erase univ _ (mem_univ a), sum_congr rfl inv, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm1,
    Nat.cast_one] at h1
  have h2 := sum_perm_apply (fun i => ∑ j, f (x i) (x j)) a
  have h3 := sum_perm_apply (fun i => f (x i) (x i)) a
  linear_combination (m : ℝ) * h1 + h2 - h3

/-- The variance of a linear permutation statistic. -/
theorem lin_var (hm : 2 ≤ m) (F c : Fin m → ℝ) (hc : ∑ t, c t = 0) :
    ((m : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin m), (∑ t, c t * F (τ t)) ^ 2
      ≤ m.factorial * ((∑ t, c t ^ 2) * ∑ j, F j ^ 2) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  -- the mean of `(F (τ s) - F (τ t)) ^ 2`
  obtain ⟨K, hK⟩ : ∃ K, ∀ s t : Fin m, s ≠ t →
      ∑ τ : Equiv.Perm (Fin m), (F (τ s) - F (τ t)) ^ 2 = K := by
    refine ⟨∑ τ : Equiv.Perm (Fin m), (F (τ ⟨0, by omega⟩) - F (τ ⟨1, by omega⟩)) ^ 2, ?_⟩
    intro s t hst
    obtain ⟨σ, h1, h2⟩ := Coupling.exists_perm
      (i := (⟨0, by omega⟩ : Fin m)) (j := ⟨1, by omega⟩) (by simp) hst
    rw [← sum_mul_right (fun τ => (F (τ ⟨0, by omega⟩) - F (τ ⟨1, by omega⟩)) ^ 2) σ]
    refine sum_congr rfl fun τ _ => ?_
    simp only [Equiv.Perm.mul_apply, h1, h2]
  have hK1 : ((m : ℝ) - 1) * K ≤ 2 * m.factorial * ∑ j, F j ^ 2 := by
    have h := pair_sum F (fun y z => (y - z) ^ 2) (fun y => by simp)
      (a := (⟨0, by omega⟩ : Fin m)) (b := ⟨1, by omega⟩) (by simp)
    rw [hK _ _ (by simp)] at h
    have e : ∑ i, ∑ j, (F i - F j) ^ 2 = 2 * m * ∑ j, F j ^ 2 - 2 * (∑ j, F j) ^ 2 := by
      have e1 : ∀ i j, (F i - F j) ^ 2 = F i ^ 2 - 2 * F i * F j + F j ^ 2 := fun i j => by ring
      simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [e] at h
    refine le_of_mul_le_mul_left (a := (m : ℝ)) ?_ (by linarith)
    have : 0 ≤ (m.factorial : ℝ) * (∑ j, F j) ^ 2 := by positivity
    linarith
  have hsq : ∀ τ : Equiv.Perm (Fin m), (∑ t, c t * F (τ t)) ^ 2
      = ∑ s, ∑ t, -(1 / 2) * (c s * c t) * (F (τ s) - F (τ t)) ^ 2 := by
    intro τ
    have e1 : ∀ s t, -(1 / 2) * (c s * c t) * (F (τ s) - F (τ t)) ^ 2
        = -(1 / 2) * (c s * F (τ s) ^ 2) * c t + (c s * F (τ s)) * (c t * F (τ t))
          - 1 / 2 * c s * (c t * F (τ t) ^ 2) := fun s t => by ring
    simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hc]
    ring
  have hsum : ∑ τ : Equiv.Perm (Fin m), (∑ t, c t * F (τ t)) ^ 2 = 1 / 2 * K * ∑ t, c t ^ 2 := by
    simp only [hsq]
    rw [sum_comm]
    have h1 : ∀ s, ∑ τ : Equiv.Perm (Fin m), ∑ t, -(1 / 2) * (c s * c t) * (F (τ s) - F (τ t)) ^ 2
        = 1 / 2 * K * c s ^ 2 := by
      intro s
      rw [sum_comm]
      simp only [← mul_sum]
      have h2 : ∀ t, -(1 / 2) * (c s * c t) * ∑ τ : Equiv.Perm (Fin m), (F (τ s) - F (τ t)) ^ 2
          = -(1 / 2) * K * c s * c t + if s = t then 1 / 2 * K * c s ^ 2 else 0 := by
        intro t
        by_cases h : s = t
        · subst h; simp; ring
        · rw [hK s t h, ite_eq_right h]; ring
      simp only [h2, sum_add_distrib, ← mul_sum, hc, sum_ite_eq, mem_univ, ite_true]
      ring
    rw [sum_congr rfl fun s _ => h1 s, ← mul_sum]
  rw [hsum]
  have h0 : 0 ≤ ∑ t, c t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have := mul_le_mul_of_nonneg_right hK1 h0
  linarith

lemma sum_ind_next (k : Fin m → ℝ) (hk : ∀ s : Fin m, ¬ (s : ℕ) + 1 < m → k s = 0) (s : Fin m) :
    ∑ s' : Fin m, k s * k s' * (if (s' : ℕ) = (s : ℕ) + 1 then (1 : ℝ) else 0) = k s * k (nx s) := by
  by_cases h : (s : ℕ) + 1 < m
  · rw [nx_of_lt h, sum_eq_single (⟨s + 1, h⟩ : Fin m)]
    · simp
    · intro b _ hb
      rw [ite_eq_right fun h2 => hb (Fin.ext h2), mul_zero]
    · intro h2; exact absurd (mem_univ _) h2
  · rw [hk s h]; simp

/-- The second moment of a statistic of neighbouring entries. -/
theorem pairstat (x : Fin m → ℝ) (φ : ℝ → ℝ → ℝ) (k : Fin m → ℝ)
    (hk : ∀ s : Fin m, ¬ (s : ℕ) + 1 < m → k s = 0) {D0 D1 D2 : ℝ}
    (h0 : ∀ a b : Fin m, a ≠ b →
      ∑ τ : Equiv.Perm (Fin m), φ (x (τ a)) (x (τ b)) * φ (x (τ a)) (x (τ b)) = D0)
    (h1 : ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c →
      ∑ τ : Equiv.Perm (Fin m), φ (x (τ a)) (x (τ b)) * φ (x (τ b)) (x (τ c)) = D1)
    (h2 : ∀ a b c d : Fin m, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
      ∑ τ : Equiv.Perm (Fin m), φ (x (τ a)) (x (τ b)) * φ (x (τ c)) (x (τ d)) = D2) :
    ∑ τ : Equiv.Perm (Fin m), (∑ s, k s * φ (x (τ s)) (x (τ (nx s)))) ^ 2
      = D0 * ∑ s, k s ^ 2 + 2 * D1 * ∑ s, k s * k (nx s)
        + D2 * ((∑ s, k s) ^ 2 - ∑ s, k s ^ 2 - 2 * ∑ s, k s * k (nx s)) := by
  classical
  have e : ∑ τ : Equiv.Perm (Fin m), (∑ s, k s * φ (x (τ s)) (x (τ (nx s)))) ^ 2
      = ∑ s, ∑ s', k s * k s' * ∑ τ : Equiv.Perm (Fin m),
          φ (x (τ s)) (x (τ (nx s))) * φ (x (τ s')) (x (τ (nx s'))) := by
    calc _ = ∑ τ : Equiv.Perm (Fin m), ∑ s, ∑ s', k s * k s'
            * (φ (x (τ s)) (x (τ (nx s))) * φ (x (τ s')) (x (τ (nx s')))) := by
          refine sum_congr rfl fun τ _ => ?_
          rw [pow_two, sum_mul_sum]
          exact sum_congr rfl fun s _ => sum_congr rfl fun s' _ => by ring
      _ = ∑ s, ∑ τ : Equiv.Perm (Fin m), ∑ s', k s * k s'
            * (φ (x (τ s)) (x (τ (nx s))) * φ (x (τ s')) (x (τ (nx s')))) := sum_comm
      _ = _ := by
          refine sum_congr rfl fun s _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun s' _ => (mul_sum _ _ _).symm
  have key : ∀ s s' : Fin m, k s * k s' * ∑ τ : Equiv.Perm (Fin m),
          φ (x (τ s)) (x (τ (nx s))) * φ (x (τ s')) (x (τ (nx s')))
      = D2 * (k s * k s') + (D0 - D2) * (k s * k s' * (if s' = s then (1 : ℝ) else 0))
        + (D1 - D2) * (k s * k s' * (if (s' : ℕ) = (s : ℕ) + 1 then (1 : ℝ) else 0))
        + (D1 - D2) * (k s' * k s * (if (s : ℕ) = (s' : ℕ) + 1 then (1 : ℝ) else 0)) := by
    intro s s'
    by_cases hs : (s : ℕ) + 1 < m
    swap
    · rw [hk s hs]; ring
    by_cases hs' : (s' : ℕ) + 1 < m
    swap
    · rw [hk s' hs']; ring
    have hab : s ≠ nx s := by
      rw [nx_of_lt hs]; exact Fin.ne_of_val_ne (show (s : ℕ) ≠ (s : ℕ) + 1 by omega)
    have hab' : s' ≠ nx s' := by
      rw [nx_of_lt hs']; exact Fin.ne_of_val_ne (show (s' : ℕ) ≠ (s' : ℕ) + 1 by omega)
    by_cases f1 : s' = s
    · subst f1
      rw [h0 _ _ hab]
      simp; ring
    have f1' : (s' : ℕ) ≠ (s : ℕ) := fun h => f1 (Fin.ext h)
    by_cases f2 : (s' : ℕ) = (s : ℕ) + 1
    · have hn : nx s = s' := by rw [nx_of_lt hs]; exact Fin.ext f2.symm
      have hcs : s ≠ nx s' := by
        rw [nx_of_lt hs']; exact Fin.ne_of_val_ne (show (s : ℕ) ≠ (s' : ℕ) + 1 by omega)
      rw [hn, h1 s s' (nx s') (hn ▸ hab) hcs hab', ite_eq_right f1, ite_eq_left f2,
        ite_eq_right (by omega)]
      ring
    by_cases f3 : (s : ℕ) = (s' : ℕ) + 1
    · have hn : nx s' = s := by rw [nx_of_lt hs']; exact Fin.ext f3.symm
      have hcs : s' ≠ nx s := by
        rw [nx_of_lt hs]; exact Fin.ne_of_val_ne (show (s' : ℕ) ≠ (s : ℕ) + 1 by omega)
      have h := h1 s' s (nx s) (hn ▸ hab') hcs hab
      rw [hn, ite_eq_right f1, ite_eq_right f2, ite_eq_left f3]
      have h' : ∑ τ : Equiv.Perm (Fin m), φ (x (τ s)) (x (τ (nx s))) * φ (x (τ s')) (x (τ s)) = D1 := by
        rw [← h]; exact sum_congr rfl fun τ _ => mul_comm _ _
      rw [h']; ring
    · have hcb : nx s ≠ s' := by
        rw [nx_of_lt hs]; exact Fin.ne_of_val_ne (show (s : ℕ) + 1 ≠ (s' : ℕ) by omega)
      have hda : s ≠ nx s' := by
        rw [nx_of_lt hs']; exact Fin.ne_of_val_ne (show (s : ℕ) ≠ (s' : ℕ) + 1 from f3)
      have hdb : nx s ≠ nx s' := by
        rw [nx_of_lt hs', nx_of_lt hs]
        exact Fin.ne_of_val_ne (show (s : ℕ) + 1 ≠ (s' : ℕ) + 1 by omega)
      rw [h2 s (nx s) s' (nx s') hab (Ne.symm f1) hcb hda hdb hab', ite_eq_right f1, ite_eq_right f2,
        ite_eq_right f3]
      ring
  rw [e, sum_congr rfl fun s _ => sum_congr rfl fun s' _ => key s s']
  have pull : ∀ (C : ℝ) (f : Fin m → Fin m → ℝ),
      ∑ s, ∑ s', C * f s s' = C * ∑ s, ∑ s', f s s' := fun C f => by simp only [mul_sum]
  simp only [sum_add_distrib]
  have t0 : ∑ s, ∑ s', k s * k s' = (∑ s, k s) ^ 2 := by rw [pow_two, sum_mul_sum]
  have t1 : ∑ s, ∑ s', k s * k s' * (if s' = s then (1 : ℝ) else 0) = ∑ s, k s ^ 2 := by
    refine sum_congr rfl fun s _ => ?_
    simp [pow_two]
  have t2 : ∑ s : Fin m, ∑ s' : Fin m, k s * k s' * (if (s' : ℕ) = (s : ℕ) + 1 then (1 : ℝ) else 0)
      = ∑ s, k s * k (nx s) := sum_congr rfl fun s _ => sum_ind_next k hk s
  have t3 : ∑ s : Fin m, ∑ s' : Fin m, k s' * k s * (if (s : ℕ) = (s' : ℕ) + 1 then (1 : ℝ) else 0)
      = ∑ s, k s * k (nx s) := by
    rw [sum_comm]; exact t2
  rw [pull, pull, pull, pull, t0, t1, t2, t3]
  ring

lemma sum_next_le (k : Fin m → ℝ) (hk : ∀ s : Fin m, ¬ (s : ℕ) + 1 < m → k s = 0) :
    |∑ s, k s * k (nx s)| ≤ ∑ s, k s ^ 2 := by
  have h1 : ∑ s, k (nx s) ^ 2 ≤ ∑ s, k s ^ 2 := by
    have h2 : ∑ s, k (nx s) ^ 2 = ∑ s ∈ univ.filter (fun s : Fin m => (s : ℕ) + 1 < m), k (nx s) ^ 2 := by
      refine (sum_subset (filter_subset _ _) fun s _ hs => ?_).symm
      have hs' : ¬ (s : ℕ) + 1 < m := fun h => hs (mem_filter.2 ⟨mem_univ _, h⟩)
      rw [nx_of_not_lt hs', hk s hs']; norm_num
    rw [h2, ← sum_image (f := fun s => k s ^ 2) (g := nx)]
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    · intro a ha b hb hab
      have ha' := (mem_filter.1 ha).2
      have hb' := (mem_filter.1 hb).2
      rw [nx_of_lt ha', nx_of_lt hb', Fin.mk.injEq] at hab
      exact Fin.ext (by omega)
  calc |∑ s, k s * k (nx s)| ≤ ∑ s, |k s * k (nx s)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, (1 / 2 * k s ^ 2 + 1 / 2 * k (nx s) ^ 2) := sum_le_sum fun s _ => by
        rw [abs_mul]
        nlinarith [sq_nonneg (|k s| - |k (nx s)|), sq_abs (k s), sq_abs (k (nx s))]
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith

/-- The crude form of `pairstat` for coefficients with sum `0`. -/
theorem pairstat_le (hm : 4 ≤ m) (x : Fin m → ℝ) (φ : ℝ → ℝ → ℝ) (k : Fin m → ℝ)
    (hk : ∀ s : Fin m, ¬ (s : ℕ) + 1 < m → k s = 0) (hk0 : ∑ s, k s = 0) {B : ℝ}
    (hB : ∀ a b : Fin m, a ≠ b → ∑ τ : Equiv.Perm (Fin m), φ (x (τ a)) (x (τ b)) ^ 2 ≤ B) :
    ∑ τ : Equiv.Perm (Fin m), (∑ s, k s * φ (x (τ s)) (x (τ (nx s)))) ^ 2
      ≤ 6 * B * ∑ s, k s ^ 2 := by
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
  rw [pairstat x φ k hk
    (fun a b hab => inv3 x (fun y z _ => φ y z * φ y z) n01 n02 n12 hab
      (c' := if a ≠ p 0 ∧ b ≠ p 0 then p 0 else if a ≠ p 1 ∧ b ≠ p 1 then p 1 else p 2)
      (by split_ifs <;> grind) (by split_ifs <;> grind))
    (fun a b c hab hac hbc => inv3 x (fun y z w => φ y z * φ z w) n01 n02 n12 hab hac hbc)
    (fun a b c d hab hac hbc had hbd hcd => inv4 x (fun y z w v => φ y z * φ w v) n01 n02 n12 n03 n13
      n23 hab hac hbc had hbd hcd), hk0]
  have b0 : ∑ τ : Equiv.Perm (Fin m), φ (x (τ (p 0))) (x (τ (p 1))) * φ (x (τ (p 0))) (x (τ (p 1)))
      ≤ B := by simpa only [pow_two] using hB _ _ n01
  have cr : ∀ a b c d : Fin m, a ≠ b → c ≠ d →
      |∑ τ : Equiv.Perm (Fin m), φ (x (τ a)) (x (τ b)) * φ (x (τ c)) (x (τ d))| ≤ B := by
    intro a b c d hab hcd
    calc _ ≤ ∑ τ : Equiv.Perm (Fin m), |φ (x (τ a)) (x (τ b)) * φ (x (τ c)) (x (τ d))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ τ : Equiv.Perm (Fin m), (1 / 2 * φ (x (τ a)) (x (τ b)) ^ 2
            + 1 / 2 * φ (x (τ c)) (x (τ d)) ^ 2) := sum_le_sum fun τ _ => by
          rw [abs_mul]
          nlinarith [sq_nonneg (|φ (x (τ a)) (x (τ b))| - |φ (x (τ c)) (x (τ d))|),
            sq_abs (φ (x (τ a)) (x (τ b))), sq_abs (φ (x (τ c)) (x (τ d)))]
      _ ≤ B := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          linarith [hB a b hab, hB c d hcd]
  have b1 := cr _ _ _ _ n01 n12
  have b2 := cr _ _ _ _ n01 n23
  have hS := sum_next_le k hk
  have hS0 : 0 ≤ ∑ s, k s ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  set S0 := ∑ s, k s ^ 2
  set S1 := ∑ s, k s * k (nx s)
  generalize ∑ τ : Equiv.Perm (Fin m), φ (x (τ (p 0))) (x (τ (p 1)))
    * φ (x (τ (p 0))) (x (τ (p 1))) = D0 at *
  generalize ∑ τ : Equiv.Perm (Fin m), φ (x (τ (p 0))) (x (τ (p 1)))
    * φ (x (τ (p 1))) (x (τ (p 2))) = D1 at *
  generalize ∑ τ : Equiv.Perm (Fin m), φ (x (τ (p 0))) (x (τ (p 1)))
    * φ (x (τ (p 2))) (x (τ (p 3))) = D2 at *
  have t1 : D1 * S1 ≤ B * S0 := by
    calc D1 * S1 ≤ |D1 * S1| := le_abs_self _
      _ = |D1| * |S1| := abs_mul _ _
      _ ≤ B * S0 := mul_le_mul b1 hS (abs_nonneg _) ((abs_nonneg _).trans b1)
  have t2 : -(D2 * S1) ≤ B * S0 := by
    calc -(D2 * S1) ≤ |D2 * S1| := neg_le_abs _
      _ = |D2| * |S1| := abs_mul _ _
      _ ≤ B * S0 := mul_le_mul b2 hS (abs_nonneg _) ((abs_nonneg _).trans b2)
  have t3 : -(D2 * S0) ≤ B * S0 := by
    have := (abs_le.1 b2).1
    nlinarith
  have t0 := mul_le_mul_of_nonneg_right b0 hS0
  linarith

end Shepp.Swap
