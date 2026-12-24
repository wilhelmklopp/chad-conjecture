import Shepp.Defs

/-! # The number of real zeros is a measurable function of the coefficients -/

open MeasureTheory

namespace Shepp

variable {n : ℕ}

/-- The zero polynomial vanishes everywhere. -/
theorem realZeros_zero : realZeros (0 : Fin (n + 1) → ℝ) = Set.univ := by
  ext x
  simp [realZeros]

/-- A nonzero polynomial of degree at most `n` has finitely many, and at most `n`, real zeros. -/
theorem finite_realZeros_and_ncard_le {a : Fin (n + 1) → ℝ} (ha : a ≠ 0) :
    (realZeros a).Finite ∧ (realZeros a).ncard ≤ n := by
  classical
  set P : Polynomial ℝ :=
    ∑ l : Fin (n + 1), Polynomial.C (a l) * Polynomial.X ^ (l : ℕ) with hP
  have hcoeff : ∀ l : Fin (n + 1), P.coeff l = a l := by
    intro l
    simp [hP, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]
  have hP0 : P ≠ 0 := by
    intro h
    apply ha
    funext l
    rw [← hcoeff l, h]
    simp
  have hdeg : P.natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp l.isLt)
  have hset : realZeros a = (P.roots.toFinset : Set ℝ) := by
    ext x
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [realZeros, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum]
  rw [hset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg)

theorem ncard_realZeros_le (a : Fin (n + 1) → ℝ) : (realZeros a).ncard ≤ n := by
  by_cases ha : a = 0
  · rw [ha, realZeros_zero, Set.infinite_univ.ncard]
    exact Nat.zero_le n
  · exact (finite_realZeros_and_ncard_le ha).2

/-- Having a zero in a fixed compact interval is a closed condition on the coefficients. -/
theorem isClosed_exists_zero_mem_Icc (p r : ℝ) :
    IsClosed {a : Fin (n + 1) → ℝ | ∃ x ∈ Set.Icc p r, x ∈ realZeros a} := by
  have hc : IsClosed {z : (Fin (n + 1) → ℝ) × Set.Icc p r |
      ∑ l : Fin (n + 1), z.1 l * (z.2 : ℝ) ^ (l : ℕ) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext a
  simp [realZeros]

/-- A finite set of reals has at least `m` elements iff it meets `m` pairwise disjoint compact
intervals with rational endpoints. -/
theorem le_ncard_iff_exists_rat_Icc {S : Set ℝ} (hS : S.Finite) (m : ℕ) :
    m ≤ S.ncard ↔ ∃ p r : Fin m → ℚ,
      (Pairwise fun i j => Disjoint (Set.Icc (p i : ℝ) (r i)) (Set.Icc (p j : ℝ) (r j))) ∧
        ∀ i, ∃ x ∈ Set.Icc (p i : ℝ) (r i), x ∈ S := by
  constructor
  · intro hm
    obtain ⟨T, hTS, hT⟩ := Set.exists_subset_card_eq hm
    have hTfin : T.Finite := hS.subset hTS
    have : Finite T := hTfin
    let e : Fin m ≃ T := (Finite.equivFinOfCardEq hT).symm
    obtain ⟨U, hU, hdisj⟩ := hTfin.t2_separation
    have key : ∀ x : ℝ, ∃ p r : ℚ, x ∈ Set.Icc (p : ℝ) r ∧ Set.Icc (p : ℝ) r ⊆ U x := by
      intro x
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU x).2 x (hU x).1
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self x hε)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
      refine ⟨p, r, ⟨hp2.le, hr1.le⟩, fun y hy => hball ?_⟩
      rw [Real.ball_eq_Ioo]
      exact ⟨hp1.trans_le hy.1, hy.2.trans_lt hr2⟩
    choose p r hmem hsub using key
    refine ⟨fun i => p (e i), fun i => r (e i), fun i j hij => ?_,
      fun i => ⟨e i, hmem _, hTS (e i).2⟩⟩
    refine (hdisj (e i).2 (e j).2 fun h => hij ?_).mono (hsub _) (hsub _)
    exact e.injective (Subtype.ext h)
  · rintro ⟨p, r, hdisj, hx⟩
    choose x hxI hxS using hx
    have hinj : Function.Injective x := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hxI i) (hij ▸ hxI j)
    calc m = (Set.range x).ncard := by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
      _ ≤ S.ncard := Set.ncard_le_ncard (Set.range_subset_iff.mpr hxS) hS

theorem measurable_ncard_realZeros :
    Measurable fun a : Fin (n + 1) → ℝ => (realZeros a).ncard := by
  refine measurable_of_Ici fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hset : (fun a : Fin (n + 1) → ℝ => (realZeros a).ncard) ⁻¹' Set.Ici m =
      {0}ᶜ ∩ ⋃ (p : Fin m → ℚ) (r : Fin m → ℚ) (_ : Pairwise fun i j =>
        Disjoint (Set.Icc (p i : ℝ) (r i)) (Set.Icc (p j : ℝ) (r j))),
        ⋂ i, {a | ∃ x ∈ Set.Icc (p i : ℝ) (r i), x ∈ realZeros a} := by
    ext a
    by_cases ha : a = 0
    · subst ha
      simp [realZeros_zero, Set.infinite_univ.ncard, hm.ne']
    · have h := le_ncard_iff_exists_rat_Icc (finite_realZeros_and_ncard_le ha).1 m
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff, ha, not_false_eq_true, true_and, Set.mem_iUnion, Set.mem_iInter,
        Set.mem_ofPred_eq, exists_prop]
      exact h
  rw [hset]
  exact (measurableSet_singleton _).compl.inter <|
    .iUnion fun p => .iUnion fun r => .iUnion fun _ => .iInter fun i =>
      (isClosed_exists_zero_mem_Icc _ _).measurableSet

end Shepp
