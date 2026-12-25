import Shepp.Ceiling.ExplicitVar

/-! # A large magnitude: the error with the sharp coupling and the range of the partial sums -/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

open DensityBound in
theorem dens_le_seven {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j)
    (hhalf : ∀ j, b j ≤ √(∑ l, b l ^ 2) / 2) (x : ℝ) : dens b x * √(∑ l, b l ^ 2) ≤ 7 / 10 :=
  (mul_le_mul_of_nonneg_right (dens_le_abs hb x) (Real.sqrt_nonneg _)).trans (dens_zero_le hb hhalf)

namespace Coupling

/-- The coupling bound for `PD - PC`. -/
theorem PD_le_sharp (v : Fin (n + 1) → ℝ) (hv : ∀ j, v j ≠ 0) {D q : ℝ}
    (hD : ∀ x, dens (fun j => |v j|) x * √(∑ j, v j ^ 2) ≤ D) (hq : 0 < q)
    (hκ : ∑ j, v j ^ 2 + (∑ j, v j) ^ 2 ≤ 2 * D * q ^ 3 * ((∑ j, v j ^ 2) * ((n : ℝ) + 2))) :
    PD v ≤ PC v + 2 * D * q := by
  classical
  have hI := interval_le_sharp v hv hD hq hκ (-|∑ j, v j|) |∑ j, v j|
  have hP : PD v ≤ avgPerm (fun σ =>
      if -|∑ j, v j| ≤ lin v (wt σ) ∧ lin v (wt σ) ≤ |∑ j, v j| then 1 else 0) := by
    unfold PD
    refine Insertion.avgPerm_mono fun σ => ?_
    by_cases h5 : |lin v (wt σ)| < |∑ j, v j|
    · rw [ite_eq_left h5, ite_eq_left (abs_le.1 h5.le)]
    · rw [ite_eq_right h5]; split_ifs <;> norm_num
  have hC : (cube (n + 1)).real {u | -|∑ j, v j| ≤ lin v u ∧ lin v u ≤ |∑ j, v j|} ≤ PC v := by
    have hsub : {u : Fin (n + 1) → ℝ | -|∑ j, v j| ≤ lin v u ∧ lin v u ≤ |∑ j, v j|}
        ⊆ {u | |lin v u| < |∑ j, v j|} ∪ ({u | lin v u ∈ Set.Icc (-|∑ j, v j|) (-|∑ j, v j|)}
          ∪ {u | lin v u ∈ Set.Icc |∑ j, v j| |∑ j, v j|}) := by
      rintro u ⟨ha, hb⟩
      by_cases h6 : |lin v u| < |∑ j, v j|
      · exact Or.inl h6
      rcases le_abs'.1 (not_lt.1 h6) with h7 | h7
      · exact Or.inr (Or.inl ⟨ha, h7⟩)
      · exact Or.inr (Or.inr ⟨h7, hb⟩)
    have c1 := (measureReal_mono (μ := cube (n + 1)) hsub).trans (measureReal_union_le _ _)
    have c2 := measureReal_union_le (μ := cube (n + 1))
      {u | lin v u ∈ Set.Icc (-|∑ j, v j|) (-|∑ j, v j|)}
      {u | lin v u ∈ Set.Icc |∑ j, v j| |∑ j, v j|}
    have c3 := prob_Icc_le (by omega) v hv (le_refl (-|∑ j, v j|))
    have c4 := prob_Icc_le (by omega) v hv (le_refl |∑ j, v j|)
    rw [sub_self, zero_div] at c3 c4
    unfold PC
    linarith
  linarith

end Coupling

namespace Insertion

/-- The insertion bound with the range of the partial sums. -/
theorem insertion_sharp (v : Fin (n + 1 + 1) → ℝ) (hv : ∀ j, v j ≠ 0) (i : Fin (n + 1 + 1))
    {D q : ℝ} (hD : ∀ x, dens (fun j => |others v i j|) x * √(∑ j, others v i j ^ 2) ≤ D)
    (hq : 0 < q) (hκ : ∑ j, others v i j ^ 2 + (∑ j, others v i j) ^ 2
      ≤ 2 * D * q ^ 3 * ((∑ j, others v i j ^ 2) * ((n : ℝ) + 2))) :
    PD v ≤ PC v + |∑ j, v j| * (2 * D * q) / |v i|
      + (|∑ j, v j| + |∑ j, others v i j|
          + 2 * √(2 * (∑ j, others v i j) ^ 2 + 4 * ∑ j, others v i j ^ 2))
        / (((n : ℝ) + 2) * |v i|) + 1 / ((n : ℝ) + 2) := by
  have hw0 : ∀ j, others v i j ≠ 0 := fun j => hv _
  have ha : 0 < |v i| := abs_pos.2 (hv i)
  set w := others v i with hw
  have en : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  let B : Equiv.Perm (Fin (n + 1)) → ℝ := fun τ => mx w τ + mx (fun j => -w j) τ
  have hB0 : ∀ τ, 0 ≤ B τ := fun τ => add_nonneg (mx_nonneg _ _) (mx_nonneg _ _)
  have hτ : ∀ τ : Equiv.Perm (Fin (n + 1)),
      (∑ r : Fin (n + 1 + 1), if |lin v (wt (ins i r τ))| < |∑ j, v j| then (1 : ℝ) else 0)
          / (((n + 1 : ℕ) : ℝ) + 1)
        ≤ unif.real {U | |v i * U + lin w (wt τ)| < |∑ j, v j|}
          + (|∑ j, v j| + (|∑ j, w j| + 2 * B τ)) / ((((n + 1 : ℕ) : ℝ) + 1) * |v i|)
          + 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
    intro τ
    refine tau_abs (n + 1) (hv i) (lin w (wt τ)) |∑ j, v j| (|∑ j, w j| + 2 * B τ)
      (abs_nonneg _) (by linarith [hB0 τ, abs_nonneg (∑ j, w j)])
      (fun r => lin v (wt (ins i r τ)))
      (fun r => ∑ j, w j * (if (τ j : ℕ) < (r : ℕ) then (-1 : ℝ) else 1))
      (fun r => ?_) (fun r => lin_ins v i r τ)
    have e : ∑ j, w j * (if (τ j : ℕ) < (r : ℕ) then (-1 : ℝ) else 1)
        = ∑ j, w j - 2 * pre w τ r := by
      unfold pre
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [e]
    have h3 := pre_le_mx w τ (Nat.lt_succ_iff.1 r.2)
    have h4 := pre_le_mx (fun j => -w j) τ (Nat.lt_succ_iff.1 r.2)
    rw [pre_neg] at h4
    have h5 : |pre w τ r| ≤ B τ := by
      rw [abs_le]
      have := mx_nonneg w τ
      have := mx_nonneg (fun j => -w j) τ
      constructor <;> simp only [B] <;> linarith
    calc |∑ j, w j - 2 * pre w τ r| ≤ |∑ j, w j| + |2 * pre w τ r| := abs_sub_le' _ _
      _ ≤ |∑ j, w j| + 2 * B τ := by
        rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith
  rw [en] at hτ
  have hPD : PD v = avgPerm (fun τ : Equiv.Perm (Fin (n + 1)) =>
      (∑ r : Fin (n + 1 + 1), if |lin v (wt (ins i r τ))| < |∑ j, v j| then (1 : ℝ) else 0)
        / ((n : ℝ) + 2)) := by
    unfold PD
    refine (avgPerm_ins i _).trans (congrArg avgPerm (funext fun τ => ?_))
    rw [en]
  have hmono : avgPerm (fun τ : Equiv.Perm (Fin (n + 1)) =>
        (∑ r : Fin (n + 1 + 1), if |lin v (wt (ins i r τ))| < |∑ j, v j| then (1 : ℝ) else 0)
          / ((n : ℝ) + 2))
      ≤ avgPerm (fun τ : Equiv.Perm (Fin (n + 1)) =>
        unif.real {U | |v i * U + lin w (wt τ)| < |∑ j, v j|}
          + (2 / (((n : ℝ) + 2) * |v i|) * B τ
            + ((|∑ j, v j| + |∑ j, w j|) / (((n : ℝ) + 2) * |v i|) + 1 / ((n : ℝ) + 2)))) :=
    avgPerm_mono fun τ => (hτ τ).trans (le_of_eq (by ring))
  rw [avgPerm_add, avgPerm_add, avgPerm_const_mul, avgPerm_const] at hmono
  have hΨ := avg_psi_le (n := n + 1) (by omega) v hv i (2 * D * q) (fun z _ => by
    have h := Coupling.interval_le_sharp w hw0 hD hq hκ (z - |v i|) (z + |v i|)
    refine le_trans (le_of_eq ?_) h
    exact congrArg avgPerm (funext fun τ => by split_ifs <;> rfl))
  have hA : avgPerm B ≤ √(2 * (∑ j, w j) ^ 2 + 4 * ∑ j, w j ^ 2) := by
    refine le_trans (le_of_eq ?_) (rng_le (n + 1) w)
    exact avgPerm_add _ _
  have hc : 0 ≤ 2 / (((n : ℝ) + 2) * |v i|) := by positivity
  have hA2 := mul_le_mul_of_nonneg_left hA hc
  have e : (|∑ j, v j| + |∑ j, w j| + 2 * √(2 * (∑ j, w j) ^ 2 + 4 * ∑ j, w j ^ 2))
        / (((n : ℝ) + 2) * |v i|)
      = (|∑ j, v j| + |∑ j, w j|) / (((n : ℝ) + 2) * |v i|)
        + 2 / (((n : ℝ) + 2) * |v i|) * √(2 * (∑ j, w j) ^ 2 + 4 * ∑ j, w j ^ 2) := by ring
  rw [hPD, e]
  linarith

end Insertion

namespace Comparison

open Insertion Coupling

theorem signed_facts {b : Fin (m + 1) → ℝ} (hb : Generic b) (hnorm : ∑ j, b j ^ 2 = 1)
    (i : Fin (m + 1)) (e : Fin m → Bool) :
    (∀ j, others b i j * sg (e j) ≠ 0) ∧ (∀ j, |others b i j * sg (e j)| = others b i j) ∧
      ∑ j, (others b i j * sg (e j)) ^ 2 = 1 - b i ^ 2 := by
  refine ⟨fun j => mul_ne_zero (hb.1 _).ne' (sg_ne_zero _), fun j => ?_, ?_⟩
  · rw [abs_mul, abs_sg, mul_one]; exact abs_of_pos (hb.1 _)
  · have : ∀ j, (others b i j * sg (e j)) ^ 2 = b (i.succAbove j) ^ 2 := fun j => by
      rw [mul_pow, pow_two (sg _), sg_sq, mul_one]; rfl
    simp only [this]
    rw [← hnorm, Fin.sum_univ_succAbove _ i]; ring

theorem avgSign_lin_sq (b : Fin (m + 1) → ℝ) :
    avgSign (fun e : Fin (m + 1) → ℝ => lin b e ^ 2) = ∑ j, b j ^ 2 := by
  have : ∀ e : Fin (m + 1) → ℝ, lin b e ^ 2 = ∑ i, ∑ j, b i * b j * (e i * e j) := by
    intro e
    unfold lin
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [this]
  rw [avgSign_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [avgSign_sum]
  simp only [avgSign_mul_left, avgSign_mul_eq]
  simp [pow_two]

/-- The direct bound for one index: at most `2 m ^ (-1/3)`. -/
theorem part_le_two {b : Fin (n + 1 + 1) → ℝ} (hb : Generic b) (hnorm : ∑ j, b j ^ 2 = 1) {t : ℝ}
    (ht0 : 0 < t) (ht : 1 ≤ t ^ 3 * ((n : ℝ) + 2)) (i : Fin (n + 1 + 1)) :
    part b i ≤ 2 * t := by
  classical
  have hS : 0 < 1 - b i ^ 2 := by
    rw [← hnorm, Fin.sum_univ_succAbove _ i, add_sub_cancel_left]
    exact sum_pos (fun j _ => pow_pos (hb.1 _) 2) univ_nonempty
  set S := 1 - b i ^ 2 with hSdef
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hle : part b i ≤ avgSign fun e : Fin (n + 1) → ℝ =>
      2 / (3 * t ^ 2 * (2 * S * ((n : ℝ) + 2))) * (S + lin (others b i) e ^ 2) + 4 / 3 * t := by
    refine avgSign_mono fun e => ?_
    split_ifs with h
    swap
    · positivity
    obtain ⟨h1, h2, h3⟩ := signed_facts hb hnorm i e
    set v : Fin (n + 1) → ℝ := fun j => others b i j * sg (e j) with hv
    have hT : lin (others b i) (fun j => sg (e j)) = ∑ j, v j := rfl
    rw [hT]
    rw [← hSdef] at h3
    set X := (S + (∑ j, v j) ^ 2) / (2 * S * ((n : ℝ) + 2)) with hX
    have hX0 : 0 < X := by positivity
    set q := X ^ (1 / 3 : ℝ) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hX0 _
    have hq3 : q ^ 3 = X := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    have h4 := PD_le_sharp v h1 (D := 1) (q := q) (fun x => by
        have := dens_le (b := fun j => |v j|) (fun j => abs_pos.2 (h1 j)) x
        simpa only [sq_abs] using this) hq0 (by
      rw [h3, hq3, hX]
      refine le_of_eq ?_
      field_simp)
    have h5 : q ≤ X / (3 * t ^ 2) + 2 / 3 * t := by
      rw [← hq3]
      have e1 : q ^ 3 / (3 * t ^ 2) + 2 / 3 * t - q = (q - t) ^ 2 * (q + 2 * t) / (3 * t ^ 2) := by
        field_simp; ring
      have : 0 ≤ (q - t) ^ 2 * (q + 2 * t) / (3 * t ^ 2) := by positivity
      linarith
    have e2 : 2 / (3 * t ^ 2 * (2 * S * ((n : ℝ) + 2))) * (S + (∑ j, v j) ^ 2)
        = 2 * (X / (3 * t ^ 2)) := by rw [hX]; field_simp
    rw [e2]
    linarith
  refine hle.trans ?_
  rw [avgSign_add, avgSign_mul_left, avgSign_add, avgSign_const, avgSign_const, avgSign_lin_sq]
  have h6 : ∑ j, others b i j ^ 2 = S := by
    rw [hSdef, ← hnorm, Fin.sum_univ_succAbove _ i, add_sub_cancel_left]; rfl
  rw [h6]
  have h7 : 2 / (3 * t ^ 2 * (2 * S * ((n : ℝ) + 2))) * (S + S) = 2 / (3 * t ^ 2 * ((n : ℝ) + 2)) := by
    field_simp
    norm_num
  rw [h7]
  have h8 : 2 / (3 * t ^ 2 * ((n : ℝ) + 2)) ≤ 2 / 3 * t := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The direct bound for a magnitude with `b i ^ 2 ≤ 1 / 2`, with the influence. -/
theorem part_le_half {b : Fin (n + 1 + 1) → ℝ} (hb : Generic b) (hnorm : ∑ j, b j ^ 2 = 1) {t : ℝ}
    (ht0 : 0 < t) (ht : 1 ≤ 2 * t ^ 3 * ((n : ℝ) + 2)) {i : Fin (n + 1 + 1)}
    (hi : b i ^ 2 ≤ 1 / 2) :
    part b i ≤ (2 * t * (1 + 27 / 50 * b i)) * infl b i := by
  have hbi := hb.1 i
  have hb1 : b i ≤ 3 / 4 := by nlinarith
  refine part_le b i _ fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := signed_facts hb hnorm i e
  set v : Fin (n + 1) → ℝ := fun j => others b i j * sg (e j) with hv
  have hT : |∑ j, v j| < b i := he
  have hT2 : (∑ j, v j) ^ 2 ≤ b i ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT.le 2
  have h4 := PD_le_sharp v h1 (D := 1) (q := t * (1 + 27 / 50 * b i ^ 2)) (fun x => by
      have := dens_le (b := fun j => |v j|) (fun j => abs_pos.2 (h1 j)) x
      simpa only [sq_abs] using this) (by positivity) (by
    rw [h3]
    set y := b i ^ 2 with hy
    have hy0 : 0 ≤ y := sq_nonneg _
    have h5 : 1 ≤ (1 + 27 / 50 * y) ^ 3 * (1 - y) := by
      have e1 : (1 + 27 / 50 * y) ^ 3 * (1 - y) - 1
          = y * (31 / 50 - 1863 / 2500 * y - 89667 / 125000 * y ^ 2 - 19683 / 125000 * y ^ 3) := by
        ring
      have e2 : y ^ 2 ≤ 1 / 4 := by nlinarith
      have e3 : y ^ 3 ≤ 1 / 8 := by nlinarith
      have e4 : 0 ≤ 31 / 50 - 1863 / 2500 * y - 89667 / 125000 * y ^ 2 - 19683 / 125000 * y ^ 3 := by
        linarith
      have := mul_nonneg hy0 e4
      linarith
    have h6 : 1 * 1 ≤ (2 * t ^ 3 * ((n : ℝ) + 2)) * ((1 + 27 / 50 * y) ^ 3 * (1 - y)) :=
      mul_le_mul ht h5 zero_le_one (by positivity)
    calc 1 - y + (∑ j, v j) ^ 2 ≤ 1 * 1 := by linarith
      _ ≤ _ := h6
      _ = _ := by ring)
  have h7 : b i ^ 2 ≤ b i := by nlinarith
  have h8 : 2 * 1 * (t * (1 + 27 / 50 * b i ^ 2)) ≤ 2 * t * (1 + 27 / 50 * b i) := by nlinarith
  linarith

/-- The direct bound for all indices together. -/
theorem direct_case {b : Fin (n + 1 + 1) → ℝ} (hb : Generic b) (hnorm : ∑ j, b j ^ 2 = 1) {t s : ℝ}
    (ht0 : 0 < t) (ht : 1 ≤ 2 * t ^ 3 * ((n : ℝ) + 2)) (hs0 : 0 < s)
    (hs : 1 ≤ s ^ 3 * ((n : ℝ) + 2)) :
    Fd b - Fc b ≤ 2 * t * (√((n : ℝ) + 2) + 27 / 50) + 2 * s := by
  classical
  rw [sub_eq_sum_part]
  set F := univ.filter fun i : Fin (n + 1 + 1) => 1 / 2 < b i ^ 2 with hF
  have hFcard : #F ≤ 1 := by
    by_contra hc
    rw [not_le, one_lt_card] at hc
    obtain ⟨i, hi, j, hj, hij⟩ := hc
    rw [hF, mem_filter] at hi hj
    have h1 : ∑ l ∈ ({i, j} : Finset _), b l ^ 2 ≤ ∑ l, b l ^ 2 :=
      sum_le_univ_sum_of_nonneg fun l => sq_nonneg _
    rw [sum_pair hij, hnorm] at h1
    linarith [hi.2, hj.2]
  have hFsum : ∑ i ∈ F, part b i ≤ 2 * s := by
    refine (sum_le_card_nsmul F _ _ fun i _ => part_le_two hb hnorm hs0 hs i).trans ?_
    rw [nsmul_eq_mul]
    have : (#F : ℝ) ≤ 1 := by exact_mod_cast hFcard
    exact mul_le_of_le_one_left (by positivity) this
  have hsub : ∑ i ∈ univ.filter (fun i => ¬ 1 / 2 < b i ^ 2), b i ^ 2 ≤ 1 := by
    rw [← hnorm]
    exact sum_le_univ_sum_of_nonneg fun l => sq_nonneg (b l)
  have h1 := sum_part_le hb (univ.filter fun i => ¬ 1 / 2 < b i ^ 2)
    (X := 2 * t * (27 / 50)) (Y := 2 * t) (D := 1) (by positivity) (by positivity) hsub
    (fun i hi => by
      rw [mem_filter, not_lt] at hi
      refine (part_le_half hb hnorm ht0 ht hi.2).trans (le_of_eq (by ring)))
  rw [Real.sqrt_one] at h1
  have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [e] at h1
  rw [← sum_filter_add_sum_filter_not univ (fun i => 1 / 2 < b i ^ 2) (fun i => part b i), ← hF]
  linarith

/-- The part of the index `i`, by inserting the larger magnitude `b p` last. -/
theorem part_le_insertion_sharp {b : Fin (n + 1 + 1 + 1) → ℝ} (hb : Generic b)
    (hnorm : ∑ j, b j ^ 2 = 1) {i p : Fin (n + 1 + 1 + 1)} (hip : p ≠ i) (hle : b i ≤ b p)
    {D q : ℝ} (hD0 : 0 ≤ D) (hq : 0 < q)
    (hD : D = 1 ∨ (D = 7 / 10 ∧ (∀ j, b j ≤ b p) ∧ (2 * b p) ^ 2 ≤ 1 - b p ^ 2 - b i ^ 2))
    (hκ : (1 - b p ^ 2 - b i ^ 2) + (b p + b i) ^ 2
      ≤ 2 * D * q ^ 3 * ((1 - b p ^ 2 - b i ^ 2) * ((n : ℝ) + 2))) :
    part b i ≤ (b i * (2 * D * q / b p)
      + (4 / (((n : ℝ) + 2) * b p) + 4 / ((n : ℝ) + 2))) * infl b i := by
  refine part_le b i _ fun e he => ?_
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hip
  obtain ⟨hvne, hvabs, hsq⟩ := signed_facts hb hnorm i e
  set v : Fin (n + 1 + 1) → ℝ := fun j => others b i j * sg (e j) with hv
  have hT : |∑ j, v j| < b i := he
  have hvj : |v j| = b p := by rw [hvabs, others, hj]
  have hbp := hb.1 p
  have hbi := hb.1 i
  have hsq0 : ∑ l, others v j l ^ 2 = 1 - b p ^ 2 - b i ^ 2 := by
    have h1 : ∑ l, v l ^ 2 = v j ^ 2 + ∑ l, others v j l ^ 2 :=
      Fin.sum_univ_succAbove (fun l => v l ^ 2) j
    have h2 : v j ^ 2 = b p ^ 2 := by rw [← sq_abs, hvj]
    linarith
  have hsum : ∑ l, v l = v j + ∑ l, others v j l := Fin.sum_univ_succAbove v j
  have hT0 : |∑ l, others v j l| ≤ b p + b i := by
    have h1 : ∑ l, others v j l = ∑ l, v l - v j := by linarith
    rw [h1]
    refine (abs_sub_le' _ _).trans ?_
    rw [hvj]; linarith
  have hT0sq : (∑ l, others v j l) ^ 2 ≤ (b p + b i) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT0 2
  have hdens : ∀ x, dens (fun l => |others v j l|) x * √(∑ l, others v j l ^ 2) ≤ D := by
    intro x
    have hb' : ∀ l, 0 < |others v j l| := fun l => abs_pos.2 (hvne _)
    have hs : ∑ l, |others v j l| ^ 2 = ∑ l, others v j l ^ 2 := by simp only [sq_abs]
    rcases hD with h | ⟨h, h1, h2⟩
    · rw [h, ← hs]; exact dens_le hb' x
    · rw [h, ← hs]
      refine dens_le_seven hb' (fun l => ?_) x
      rw [hs, hsq0]
      have h3 : 2 * b p ≤ √(1 - b p ^ 2 - b i ^ 2) := Real.le_sqrt_of_sq_le h2
      have h4 : |others v j l| ≤ b p := by
        show |v (j.succAbove l)| ≤ b p
        rw [hvabs]; exact h1 _
      linarith
  have h := insertion_sharp v hvne j hdens hq (by
    rw [hsq0]
    linarith)
  rw [hvj, hsq0] at h
  have h1 : |∑ l, v l| * (2 * D * q) / b p ≤ b i * (2 * D * q / b p) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hT.le (by positivity)
  have hR : √(2 * (∑ l, others v j l) ^ 2 + 4 * (1 - b p ^ 2 - b i ^ 2)) ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    nlinarith [sq_nonneg (b p - b i)]
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h2 : (|∑ l, v l| + |∑ l, others v j l|
        + 2 * √(2 * (∑ l, others v j l) ^ 2 + 4 * (1 - b p ^ 2 - b i ^ 2)))
        / (((n : ℝ) + 2) * b p)
      ≤ 4 / (((n : ℝ) + 2) * b p) + 3 / ((n : ℝ) + 2) := by
    have e1 : 3 / ((n : ℝ) + 2) = 3 * b p / (((n : ℝ) + 2) * b p) := by field_simp
    rw [e1, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  have e2 : 4 / ((n : ℝ) + 2) = 3 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) := by ring
  rw [e2]
  linarith

end Comparison

end Shepp
