import Shepp.Basic

/-! # Lemma 1 (deterministic): record heights force real zeros -/

open Finset

namespace Shepp

variable {n : ℕ}

/-- If all exponent gaps to `j` at `x = exp y` are at least `n + 1`, the polynomial has the sign
of `a j` there. -/
theorem sign_of_gap (a E : Fin (n + 1) → ℝ) (H y : ℝ) (ha : ∀ l, |a l| = Real.exp (H - E l))
    (j : Fin (n + 1))
    (hgap : ∀ l, l ≠ j → (n : ℝ) + 1 ≤ E l - E j + ((j : ℕ) - (l : ℕ) : ℝ) * y) :
    0 < a j * ∑ l : Fin (n + 1), a l * Real.exp y ^ (l : ℕ) := by
  have habs : ∀ l : Fin (n + 1),
      |a l * Real.exp y ^ (l : ℕ)| = Real.exp (H - E l + (l : ℕ) * y) := by
    intro l
    rw [abs_mul, ha, abs_of_pos (pow_pos (Real.exp_pos y) _), ← Real.exp_natCast_mul, ← Real.exp_add]
  set T : ℝ := a j * Real.exp y ^ (j : ℕ) with hT
  set R : ℝ := ∑ l ∈ univ.erase j, a l * Real.exp y ^ (l : ℕ) with hR
  have hsum : ∑ l : Fin (n + 1), a l * Real.exp y ^ (l : ℕ) = T + R :=
    (add_sum_erase univ (fun l : Fin (n + 1) => a l * Real.exp y ^ (l : ℕ)) (mem_univ j)).symm
  have hTpos : 0 < |T| := by rw [hT, habs]; exact Real.exp_pos _
  have hRle : |R| ≤ n * (Real.exp (-((n : ℝ) + 1)) * |T|) := by
    calc |R| ≤ ∑ l ∈ univ.erase j, |a l * Real.exp y ^ (l : ℕ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ univ.erase j, Real.exp (-((n : ℝ) + 1)) * |T| := by
          refine sum_le_sum fun l hl => ?_
          rw [hT, habs, habs, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have := hgap l (ne_of_mem_erase hl)
          linarith
      _ = n * (Real.exp (-((n : ℝ) + 1)) * |T|) := by
          rw [sum_const, card_erase_of_mem (mem_univ j), nsmul_eq_mul]
          simp
  have hexp : (n : ℝ) * Real.exp (-((n : ℝ) + 1)) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have := Real.add_one_le_exp ((n : ℝ) + 1)
    linarith
  have hRT : |R| < |T| := by
    calc |R| ≤ (n * Real.exp (-((n : ℝ) + 1))) * |T| := by rw [mul_assoc]; exact hRle
      _ < 1 * |T| := mul_lt_mul_of_pos_right hexp hTpos
      _ = |T| := one_mul _
  have hTR : 0 < T * (T + R) := by
    have h1 : -(|T| * |R|) ≤ T * R := by rw [← abs_mul]; exact neg_abs_le _
    have h2 : |T| * |R| < |T| * |T| := mul_lt_mul_of_pos_left hRT hTpos
    have h3 : |T| * |T| = T * T := abs_mul_abs_self T
    nlinarith
  rw [hsum]
  have h4 : T * (T + R) = (a j * (T + R)) * Real.exp y ^ (j : ℕ) := by rw [hT]; ring
  rw [h4] at hTR
  exact pos_of_mul_pos_left hTR (pow_pos (Real.exp_pos y) _).le

/-- Intermediate value theorem along `S`: each sign change of `w` gives its own zero of `f`. -/
theorem signChanges_le_ncard_zeros (f : ℝ → ℝ) (hf : Continuous f) (S : Finset (Fin (n + 1)))
    (w t : Fin (n + 1) → ℝ) (ht : ∀ i ∈ S, ∀ j ∈ S, i < j → t i < t j)
    (hw : ∀ j ∈ S, 0 < w j * f (t j)) (Z : Set ℝ) (hZ : Z.Finite)
    (hfZ : ∀ i ∈ S, ∀ j ∈ S, ∀ x, t i < x → x < t j → f x = 0 → x ∈ Z) :
    signChanges S w ≤ Z.ncard := by
  classical
  have hex : ∀ p : Fin (n + 1) × Fin (n + 1), ∃ x : ℝ, p ∈ nbrs S → w p.1 * w p.2 < 0 →
      t p.1 < x ∧ x < t p.2 ∧ f x = 0 := by
    intro p
    by_cases h : p ∈ nbrs S ∧ w p.1 * w p.2 < 0
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    obtain ⟨hp, hneg⟩ := h
    simp only [nbrs, mem_filter, mem_product] at hp
    obtain ⟨⟨h1, h2⟩, hlt, -⟩ := hp
    have hw1 := hw _ h1
    have hw2 := hw _ h2
    have hle := (ht _ h1 _ h2 hlt).le
    have key : ∃ x ∈ Set.Ioo (t p.1) (t p.2), f x = 0 := by
      rcases mul_neg_iff.mp hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have f1 : 0 < f (t p.1) := pos_of_mul_pos_right hw1 ha.le
        have f2 : f (t p.2) < 0 := by
          by_contra hc
          exact absurd hw2 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hb.le (not_lt.mp hc)))
        exact intermediate_value_Ioo' hle hf.continuousOn ⟨f2, f1⟩
      · have f2 : 0 < f (t p.2) := pos_of_mul_pos_right hw2 hb.le
        have f1 : f (t p.1) < 0 := by
          by_contra hc
          exact absurd hw1 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg ha.le (not_lt.mp hc)))
        exact intermediate_value_Ioo hle hf.continuousOn ⟨f1, f2⟩
    obtain ⟨x, hx, hfx⟩ := key
    exact ⟨x, fun _ _ => ⟨hx.1, hx.2, hfx⟩⟩
  choose z hz using hex
  have hmono : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → t i ≤ t j := by
    intro i hi j hj hij
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (ht i hi j hj h).le
  unfold signChanges
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn z ?_ ?_ hZ
  · intro p hp
    rw [mem_coe, mem_filter] at hp
    obtain ⟨h1, h2, h3⟩ := hz p hp.1 hp.2
    have hp' := hp.1
    simp only [nbrs, mem_filter, mem_product] at hp'
    exact hfZ _ hp'.1.1 _ hp'.1.2 _ h1 h2 h3
  · intro p hp q hq hpq
    rw [mem_coe, mem_filter] at hp hq
    obtain ⟨p1, p2, -⟩ := hz p hp.1 hp.2
    obtain ⟨q1, q2, -⟩ := hz q hq.1 hq.2
    have hp' := hp.1
    have hq' := hq.1
    simp only [nbrs, mem_filter, mem_product] at hp' hq'
    obtain ⟨⟨hp1, hp2⟩, hplt, hpn⟩ := hp'
    obtain ⟨⟨hq1, hq2⟩, hqlt, hqn⟩ := hq'
    have a1 : p.1 < q.2 := by
      by_contra hc
      have := hmono _ hq2 _ hp1 (not_lt.mp hc)
      linarith
    have a2 : q.1 < p.2 := by
      by_contra hc
      have := hmono _ hp2 _ hq1 (not_lt.mp hc)
      linarith
    have b1 : ¬ p.1 < q.1 := fun h => hpn _ hq1 ⟨h, a2⟩
    have b2 : ¬ q.1 < p.1 := fun h => hqn _ hp1 ⟨h, a1⟩
    have b3 : ¬ p.2 < q.2 := fun h => hqn _ hp2 ⟨a2, h⟩
    have b4 : ¬ q.2 < p.2 := fun h => hpn _ hq2 ⟨a1, h⟩
    exact Prod.ext (le_antisymm (not_lt.mp b2) (not_lt.mp b1))
      (le_antisymm (not_lt.mp b4) (not_lt.mp b3))

/-- A polynomial with a nonzero coefficient has finitely many real zeros. -/
theorem realZeros_finite (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (hj : a j ≠ 0) :
    (realZeros a).Finite := by
  classical
  let q : Polynomial ℝ := ∑ l : Fin (n + 1), Polynomial.C (a l) * Polynomial.X ^ (l : ℕ)
  have hq : q ≠ 0 := by
    intro h
    apply hj
    have hc : q.coeff (j : ℕ) = a j := by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [sum_eq_single j]
      · simp
      · intro l _ hl
        have : (j : ℕ) ≠ (l : ℕ) := fun h => hl (Fin.ext h.symm)
        simp [this]
      · simp
    rw [← hc, h, Polynomial.coeff_zero]
  refine (q.roots.toFinset.finite_toSet).subset fun x hx => ?_
  rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
  simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact hx

/-- Along `S` the sign changes give zeros larger than `1`. -/
theorem signChanges_suf_le (a E : Fin (n + 1) → ℝ) (H : ℝ)
    (ha : ∀ l, |a l| = Real.exp (H - E l)) (hE : ∀ l, 0 ≤ E l) (S : Finset (Fin (n + 1)))
    (hS : ∀ j ∈ S, 1 ≤ E j ∧ ∀ l, j < l → ((n : ℝ) + 2) ^ 2 * E j ≤ E l)
    (hfin : (realZeros a).Finite) :
    signChanges S a ≤ (realZeros a ∩ Set.Ioi 1).ncard := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine signChanges_le_ncard_zeros (fun x => ∑ l : Fin (n + 1), a l * x ^ (l : ℕ))
    (by fun_prop) S a (fun j => Real.exp (((n : ℝ) + 2) * E j)) ?_ ?_ _
    (hfin.subset Set.inter_subset_left) ?_
  · intro i hi j _ hij
    apply Real.exp_lt_exp.mpr
    obtain ⟨h1, h2⟩ := hS i hi
    have h3 := h2 j hij
    apply mul_lt_mul_of_pos_left _ (by linarith)
    have h4 : 0 ≤ (n : ℝ) * E i := by positivity
    have h5 : 0 ≤ (n : ℝ) ^ 2 * E i := by positivity
    linarith
  · intro j hj
    obtain ⟨h1, h2⟩ := hS j hj
    refine sign_of_gap a E H _ ha j fun l hl => ?_
    have hln : ((l : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp l.isLt
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hy : 0 ≤ ((n : ℝ) + 2) * E j := by positivity
    rcases lt_or_gt_of_ne hl with h | h
    · have h4 : ((l : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      have h5 : 1 * (((n : ℝ) + 2) * E j) ≤ (((j : ℕ) : ℝ) - (l : ℕ)) * (((n : ℝ) + 2) * E j) :=
        mul_le_mul_of_nonneg_right (by linarith) hy
      have := hE l
      nlinarith
    · have h3 := h2 l h
      have h5 : (-(n : ℝ)) * (((n : ℝ) + 2) * E j)
          ≤ (((j : ℕ) : ℝ) - (l : ℕ)) * (((n : ℝ) + 2) * E j) :=
        mul_le_mul_of_nonneg_right (by linarith) hy
      nlinarith
  · intro i _ j _ x hx _ hfx
    refine ⟨hfx, Set.mem_Ioi.mpr (lt_of_le_of_lt ?_ hx)⟩
    apply Real.one_le_exp
    have := hE i
    positivity

/-- Along `P` the sign changes give zeros in `(0, 1)`. -/
theorem signChanges_pre_le (a E : Fin (n + 1) → ℝ) (H : ℝ)
    (ha : ∀ l, |a l| = Real.exp (H - E l)) (hE : ∀ l, 0 ≤ E l) (P : Finset (Fin (n + 1)))
    (hP : ∀ j ∈ P, 1 ≤ E j ∧ ∀ l, l < j → ((n : ℝ) + 2) ^ 2 * E j ≤ E l)
    (hfin : (realZeros a).Finite) :
    signChanges P a ≤ (realZeros a ∩ Set.Ioo 0 1).ncard := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine signChanges_le_ncard_zeros (fun x => ∑ l : Fin (n + 1), a l * x ^ (l : ℕ))
    (by fun_prop) P a (fun j => Real.exp (-(((n : ℝ) + 2) * E j))) ?_ ?_ _
    (hfin.subset Set.inter_subset_left) ?_
  · intro i _ j hj hij
    apply Real.exp_lt_exp.mpr
    obtain ⟨h1, h2⟩ := hP j hj
    have h3 := h2 i hij
    apply neg_lt_neg
    apply mul_lt_mul_of_pos_left _ (by linarith)
    have h4 : 0 ≤ (n : ℝ) * E j := by positivity
    have h5 : 0 ≤ (n : ℝ) ^ 2 * E j := by positivity
    linarith
  · intro j hj
    obtain ⟨h1, h2⟩ := hP j hj
    refine sign_of_gap a E H _ ha j fun l hl => ?_
    have hjn : ((j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have hl0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
    have hy : 0 ≤ ((n : ℝ) + 2) * E j := by positivity
    rcases lt_or_gt_of_ne hl with h | h
    · have h3 := h2 l h
      have h5 : (-(n : ℝ)) * (((n : ℝ) + 2) * E j)
          ≤ (((l : ℕ) : ℝ) - (j : ℕ)) * (((n : ℝ) + 2) * E j) :=
        mul_le_mul_of_nonneg_right (by linarith) hy
      nlinarith
    · have h4 : ((j : ℕ) : ℝ) + 1 ≤ ((l : ℕ) : ℝ) := by exact_mod_cast h
      have h5 : 1 * (((n : ℝ) + 2) * E j) ≤ (((l : ℕ) : ℝ) - (j : ℕ)) * (((n : ℝ) + 2) * E j) :=
        mul_le_mul_of_nonneg_right (by linarith) hy
      have := hE l
      nlinarith
  · intro i _ j _ x hx hx' hfx
    refine ⟨hfx, (Real.exp_pos _).trans hx, lt_of_lt_of_le hx' ?_⟩
    apply Real.exp_le_one_iff.mpr
    have := hE j
    have : 0 ≤ ((n : ℝ) + 2) * E j := by positivity
    linarith

/-- The real zeros of `alt a` are the negatives of those of `a`. -/
theorem mem_realZeros_alt (a : Fin (n + 1) → ℝ) (x : ℝ) :
    x ∈ realZeros (alt a) ↔ -x ∈ realZeros a := by
  have h : ∀ l : Fin (n + 1), alt a l * x ^ (l : ℕ) = a l * (-x) ^ (l : ℕ) := by
    intro l
    rw [alt, neg_pow x]
    ring
  simp only [realZeros, Set.mem_ofPred_eq, h]

/-- Counting zeros of `alt a` in `I` is counting zeros of `a` in `-I`. -/
theorem ncard_realZeros_alt (a : Fin (n + 1) → ℝ) (I : Set ℝ) :
    (realZeros (alt a) ∩ I).ncard = (realZeros a ∩ {x | -x ∈ I}).ncard := by
  rw [← Set.ncard_image_of_injective (realZeros a ∩ {x | -x ∈ I}) (neg_injective (G := ℝ))]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, mem_realZeros_alt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨-x, ⟨h1, by rwa [neg_neg]⟩, neg_neg x⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨by rwa [neg_neg], h2⟩

/-- **Lemma 1.** `log |a l| = H - E l` with `E l ≥ 0`. If every `j ∈ S` is far below all later
heights and every `j ∈ P` far below all earlier ones, then each sign change along `S` or `P`, of the
coefficients or of the coefficients with alternating signs, gives a real zero of its own. -/
theorem signChanges_le_ncard (a E : Fin (n + 1) → ℝ) (H : ℝ)
    (ha : ∀ l, |a l| = Real.exp (H - E l)) (hE : ∀ l, 0 ≤ E l) (S P : Finset (Fin (n + 1)))
    (hS : ∀ j ∈ S, 1 ≤ E j ∧ ∀ l, j < l → ((n : ℝ) + 2) ^ 2 * E j ≤ E l)
    (hP : ∀ j ∈ P, 1 ≤ E j ∧ ∀ l, l < j → ((n : ℝ) + 2) ^ 2 * E j ≤ E l) :
    signChanges S a + signChanges S (alt a) + signChanges P a + signChanges P (alt a)
      ≤ (realZeros a).ncard := by
  have hne : ∀ b : Fin (n + 1) → ℝ, (∀ l, |b l| = Real.exp (H - E l)) → b 0 ≠ 0 := fun b hb =>
    abs_pos.mp (by rw [hb]; exact Real.exp_pos _)
  have ha' : ∀ l, |alt a l| = Real.exp (H - E l) := by
    intro l
    rw [alt, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ha]
  have hfin := realZeros_finite a 0 (hne a ha)
  have hfin' := realZeros_finite (alt a) 0 (hne _ ha')
  have h1 := signChanges_suf_le a E H ha hE S hS hfin
  have h2 := signChanges_suf_le (alt a) E H ha' hE S hS hfin'
  have h3 := signChanges_pre_le a E H ha hE P hP hfin
  have h4 := signChanges_pre_le (alt a) E H ha' hE P hP hfin'
  rw [ncard_realZeros_alt] at h2 h4
  have hf : ∀ I : Set ℝ, (realZeros a ∩ I).Finite := fun I => hfin.subset Set.inter_subset_left
  have hd : ∀ I J : Set ℝ, (∀ x, x ∈ I → x ∉ J) →
      (realZeros a ∩ (I ∪ J)).ncard = (realZeros a ∩ I).ncard + (realZeros a ∩ J).ncard := by
    intro I J hIJ
    rw [Set.inter_union_distrib_left]
    exact Set.ncard_union_eq
      (Set.disjoint_left.mpr fun x hx hx' => hIJ x hx.2 hx'.2) (hf I) (hf J)
  have e1 := hd (Set.Ioi 1) {x | -x ∈ Set.Ioi (1 : ℝ)} (by
    intro x hx hx'
    simp only [Set.mem_Ioi, Set.mem_ofPred_eq] at hx hx'
    linarith)
  have e2 := hd (Set.Ioi 1 ∪ {x | -x ∈ Set.Ioi (1 : ℝ)}) (Set.Ioo 0 1) (by
    intro x hx hx'
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioo] at hx hx'
    rcases hx with hx | hx <;> linarith [hx'.1, hx'.2])
  have e3 := hd (Set.Ioi 1 ∪ {x | -x ∈ Set.Ioi (1 : ℝ)} ∪ Set.Ioo 0 1)
    {x | -x ∈ Set.Ioo (0 : ℝ) 1} (by
    intro x hx hx'
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioo] at hx hx'
    rcases hx with (hx | hx) | hx
    · linarith [hx'.1, hx'.2]
    · linarith [hx'.1, hx'.2]
    · linarith [hx.1, hx'.1])
  have hle := Set.ncard_le_ncard (Set.inter_subset_left : realZeros a ∩
    (Set.Ioi 1 ∪ {x | -x ∈ Set.Ioi (1 : ℝ)} ∪ Set.Ioo 0 1 ∪ {x | -x ∈ Set.Ioo (0 : ℝ) 1})
      ⊆ realZeros a) hfin
  omega

end Shepp
