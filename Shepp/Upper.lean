import Shepp.Zeros

/-! # Upper bound for the number of zeros when all heights are separated -/

open Finset

namespace Shepp

variable {n : ℕ}

/-- A sum in which one term `t j` beats all others, except possibly a term `t i` of the same sign,
is not zero. -/
theorem sum_ne_zero_of_dominant (t : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hnδ : n * δ < 1) (hj : t j ≠ 0) (hij : 0 ≤ t j * t i)
    (h : ∀ l, l ≠ i → l ≠ j → |t l| ≤ δ * |t j|) : ∑ l, t l ≠ 0 := by
  intro h0
  have hsq : 0 < t j * t j := mul_self_pos.mpr hj
  have h1 : ∀ l ∈ univ.erase j, -(δ * (t j * t j)) ≤ t j * t l := by
    intro l hl
    by_cases hli : l = i
    · subst hli
      have : 0 ≤ δ * (t j * t j) := mul_nonneg hδ hsq.le
      linarith
    · have h2 := mul_le_mul_of_nonneg_left (h l hli (ne_of_mem_erase hl)) (abs_nonneg (t j))
      have h3 : |t j| * (δ * |t j|) = δ * (t j * t j) := by
        rw [← abs_mul_abs_self (t j)]; ring
      have h4 := neg_abs_le (t j * t l)
      rw [abs_mul] at h4
      linarith
  have h2 := card_nsmul_le_sum _ _ _ h1
  rw [card_erase_of_mem (mem_univ j), nsmul_eq_mul, card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at h2
  have h3 : t j * t j + ∑ l ∈ univ.erase j, t j * t l = 0 := by
    rw [add_sum_erase univ (fun l => t j * t l) (mem_univ j), ← mul_sum, h0, mul_zero]
  have h4 : (n * δ) * (t j * t j) < 1 * (t j * t j) := mul_lt_mul_of_pos_right hnδ hsq
  linarith

theorem arith_far (m e : ℝ) (hm : 0 ≤ m) (he : 1 ≤ e) :
    2 * (m + 2) + e + m * ((m + 2) * e) ≤ 8 * (m + 2) ^ 3 * e := by
  have h1 : 0 ≤ e * (8 * m ^ 3 + 47 * m ^ 2 + 92 * m + 59) := by positivity
  have h2 : (m + 2) * 1 ≤ (m + 2) * e := mul_le_mul_of_nonneg_left he (by linarith)
  linarith

theorem arith_near (m e : ℝ) (hm : 0 ≤ m) (he : 1 ≤ e) :
    m * (e + 3 * (m + 2)) + (m + 2) + e ≤ 8 * (m + 2) ^ 3 * e := by
  have h1 : 0 ≤ e * (8 * m ^ 3 + 45 * m ^ 2 + 88 * m + 61) := by positivity
  have h2 : (3 * m ^ 2 + 7 * m + 2) * 1 ≤ (3 * m ^ 2 + 7 * m + 2) * e :=
    mul_le_mul_of_nonneg_left he (by positivity)
  linarith

theorem sq_mul_exp_lt_one (n : ℕ) :
    (n : ℝ) * (n * Real.exp (-(2 * ((n : ℝ) + 2)))) < 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (n : ℝ) * Real.exp (-((n : ℝ) + 2)) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have := Real.add_one_le_exp ((n : ℝ) + 2)
    linarith
  have h2 : Real.exp (-(2 * ((n : ℝ) + 2)))
      = Real.exp (-((n : ℝ) + 2)) * Real.exp (-((n : ℝ) + 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : 0 ≤ (n : ℝ) * Real.exp (-((n : ℝ) + 2)) := by positivity
  calc (n : ℝ) * (n * Real.exp (-(2 * ((n : ℝ) + 2))))
      = (n * Real.exp (-((n : ℝ) + 2))) * (n * Real.exp (-((n : ℝ) + 2))) := by rw [h2]; ring
    _ < 1 := by nlinarith

/-- `y` lies in the range where the terms `i` and `j` exchange dominance. -/
def Cross (E : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (y : ℝ) : Prop :=
  ((n : ℝ) + 2) * E i ≤ y ∧ y ≤ ((n : ℝ) + 2) * E j ∧
    E j - E i - ((n : ℝ) + 2) ≤ (((j : ℕ) : ℝ) - (i : ℕ)) * y

/-- `j` is the lowest place after `i`, by a wide margin, and is itself far above `i`. -/
def Next (E : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) : Prop :=
  i < j ∧ 8 * ((n : ℝ) + 2) ^ 3 * E i ≤ E j ∧
    ∀ l, i < l → l ≠ j → 8 * ((n : ℝ) + 2) ^ 3 * E j ≤ E l

/-- For `l` after `i`, `l ≠ j`, the term `l` is far below the term `k` when `y ≤ (n + 2) E j`. -/
theorem gap_after (E : Fin (n + 1) → ℝ) (hE : ∀ l, 1 ≤ E l) (k j l : Fin (n + 1)) (y : ℝ)
    (hy0 : 0 ≤ y) (hy : y ≤ ((n : ℝ) + 2) * E j) (hk : E k ≤ E j)
    (hl : 8 * ((n : ℝ) + 2) ^ 3 * E j ≤ E l) :
    2 * ((n : ℝ) + 2) ≤ E l - E k + (((k : ℕ) : ℝ) - (l : ℕ)) * y := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hln : ((l : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp l.isLt
  have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (-(n : ℝ)) * y ≤ (((k : ℕ) : ℝ) - (l : ℕ)) * y :=
    mul_le_mul_of_nonneg_right (by linarith) hy0
  have h2 : (n : ℝ) * y ≤ n * (((n : ℝ) + 2) * E j) := mul_le_mul_of_nonneg_left hy hn
  have h3 := arith_far n (E j) hn (hE j)
  linarith

/-- In the crossing range all terms other than `i` and `j` are far below the term `j`. -/
theorem gap_cross (E : Fin (n + 1) → ℝ) (hE : ∀ l, 1 ≤ E l) (i j : Fin (n + 1)) (hij : Next E i j)
    (y : ℝ) (hy : Cross E i j y) (l : Fin (n + 1)) (hli : l ≠ i) (hlj : l ≠ j) :
    2 * ((n : ℝ) + 2) ≤ E l - E j + (((j : ℕ) : ℝ) - (l : ℕ)) * y := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨hlt, hEij, hnext⟩ := hij
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hi1 := hE i
  have hy0 : 0 ≤ y := le_trans (by positivity) hy1
  rcases lt_or_gt_of_ne hli with h | h
  · have hjn : ((j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hij' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
    have hli' : ((l : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
    have h1 : (((j : ℕ) : ℝ) - (i : ℕ)) * y ≤ n * y :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    have h2 := arith_near n (E i) hn hi1
    have h3 : E i + 3 * ((n : ℝ) + 2) ≤ y := by
      refine le_of_mul_le_mul_left (a := (n : ℝ)) ?_ (by linarith)
      linarith
    have h4 : 1 * y ≤ (((i : ℕ) : ℝ) - (l : ℕ)) * y :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    have := hE l
    linarith
  · exact gap_after E hE j j l y hy0 hy2 le_rfl (hnext l h hlj)

theorem abs_term (a E : Fin (n + 1) → ℝ) (H : ℝ) (ha : ∀ l, |a l| = Real.exp (H - E l))
    (c y : ℝ) (l : Fin (n + 1)) :
    |a l * Real.exp ((((l : ℕ) : ℝ) - c) * y)| = Real.exp (H - E l + (((l : ℕ) : ℝ) - c) * y) := by
  rw [abs_mul, ha, Real.abs_exp, ← Real.exp_add]

/-- The shifted sum vanishes at zeros. -/
theorem shifted_sum_eq_zero (a : Fin (n + 1) → ℝ) (y c : ℝ)
    (h : ∑ l : Fin (n + 1), a l * Real.exp y ^ (l : ℕ) = 0) :
    ∑ l : Fin (n + 1), a l * Real.exp ((((l : ℕ) : ℝ) - c) * y) = 0 := by
  have : ∀ l : Fin (n + 1), a l * Real.exp ((((l : ℕ) : ℝ) - c) * y)
      = (a l * Real.exp y ^ (l : ℕ)) * Real.exp (-(c * y)) := by
    intro l
    rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 2; ring
  simp only [this]
  rw [← sum_mul, h, zero_mul]

/-- A zero in the crossing range forces opposite signs. -/
theorem neg_of_cross (a E : Fin (n + 1) → ℝ) (H : ℝ) (ha : ∀ l, |a l| = Real.exp (H - E l))
    (hE : ∀ l, 1 ≤ E l) (i j : Fin (n + 1)) (hij : Next E i j) (y : ℝ) (hy : Cross E i j y)
    (h0 : ∑ l : Fin (n + 1), a l * Real.exp y ^ (l : ℕ) = 0) : a i * a j < 0 := by
  by_contra hc
  have hn1 : (1 : ℝ) ≤ n := by
    have h1 := hij.1
    have h2 := j.isLt
    have : 1 ≤ n := by rw [Fin.lt_def] at h1; omega
    exact_mod_cast this
  have h1 := shifted_sum_eq_zero a y 0 h0
  refine sum_ne_zero_of_dominant (fun l => a l * Real.exp ((((l : ℕ) : ℝ) - 0) * y)) i j
    (n * Real.exp (-(2 * ((n : ℝ) + 2)))) (by positivity) (sq_mul_exp_lt_one n) ?_ ?_ ?_ h1
  · rw [← abs_pos, abs_term a E H ha]; exact Real.exp_pos _
  · have h2 : 0 ≤ (a i * a j) * (Real.exp ((((i : ℕ) : ℝ) - 0) * y)
        * Real.exp ((((j : ℕ) : ℝ) - 0) * y)) := mul_nonneg (not_lt.mp hc) (by positivity)
    calc (0 : ℝ) ≤ _ := h2
      _ = _ := by ring
  · intro l hli hlj
    have h3 := gap_cross E hE i j hij y hy l hli hlj
    simp only [abs_term a E H ha]
    rw [mul_assoc, ← Real.exp_add]
    calc Real.exp (H - E l + (((l : ℕ) : ℝ) - 0) * y)
        ≤ Real.exp (-(2 * ((n : ℝ) + 2)) + (H - E j + (((j : ℕ) : ℝ) - 0) * y)) := by
          apply Real.exp_le_exp.mpr; linarith
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hn1

/-- There is at most one zero in the crossing range. -/
theorem cross_unique (a E : Fin (n + 1) → ℝ) (H : ℝ) (ha : ∀ l, |a l| = Real.exp (H - E l))
    (hE : ∀ l, 1 ≤ E l) (i j : Fin (n + 1)) (hij : Next E i j) (y z : ℝ) (hy : Cross E i j y)
    (hz : Cross E i j z) (hyz : y < z)
    (h0 : ∑ l : Fin (n + 1), a l * Real.exp y ^ (l : ℕ) = 0)
    (h1 : ∑ l : Fin (n + 1), a l * Real.exp z ^ (l : ℕ) = 0) : False := by
  have hij' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij.1
  let g : ℝ → ℝ := fun s => ∑ l : Fin (n + 1), a l * Real.exp ((((l : ℕ) : ℝ) - (i : ℕ)) * s)
  let g' : ℝ → ℝ := fun s => ∑ l : Fin (n + 1),
    (((l : ℕ) : ℝ) - (i : ℕ)) * (a l * Real.exp ((((l : ℕ) : ℝ) - (i : ℕ)) * s))
  have hg : ∀ s, HasDerivAt g (g' s) s := by
    intro s
    refine HasDerivAt.fun_sum fun l _ => ?_
    have h2 := (((hasDerivAt_id' s).const_mul (((l : ℕ) : ℝ) - (i : ℕ))).exp).const_mul (a l)
    convert h2 using 1
    ring
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  obtain ⟨c, hc, hgc0⟩ := exists_hasDerivAt_eq_zero hyz hgc.continuousOn
    ((shifted_sum_eq_zero a y _ h0).trans (shifted_sum_eq_zero a z _ h1).symm) (fun s _ => hg s)
  have hcc : Cross E i j c := by
    refine ⟨hy.1.trans hc.1.le, hc.2.le.trans hz.2.1, hy.2.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left hc.1.le (by linarith)
  refine sum_ne_zero_of_dominant
    (fun l => (((l : ℕ) : ℝ) - (i : ℕ)) * (a l * Real.exp ((((l : ℕ) : ℝ) - (i : ℕ)) * c))) i j
    (n * Real.exp (-(2 * ((n : ℝ) + 2)))) (by positivity) (sq_mul_exp_lt_one n) ?_ ?_ ?_ hgc0
  · refine mul_ne_zero (by linarith) ?_
    rw [← abs_pos, abs_term a E H ha]; exact Real.exp_pos _
  · simp
  · intro l hli hlj
    have h3 := gap_cross E hE i j hij c hcc l hli hlj
    simp only [abs_mul (((_ : ℕ) : ℝ) - ((i : ℕ) : ℝ)), abs_term a E H ha]
    have hl : |((l : ℕ) : ℝ) - (i : ℕ)| ≤ n := by
      have h4 : ((l : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp l.isLt
      have h5 : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      have h6 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
      have h7 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have hj : 1 ≤ |((j : ℕ) : ℝ) - (i : ℕ)| := le_trans (by linarith) (le_abs_self _)
    have he : Real.exp (H - E l + (((l : ℕ) : ℝ) - (i : ℕ)) * c)
        ≤ Real.exp (-(2 * ((n : ℝ) + 2))) * Real.exp (H - E j + (((j : ℕ) : ℝ) - (i : ℕ)) * c) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr; linarith
    calc _ ≤ (n : ℝ) * (Real.exp (-(2 * ((n : ℝ) + 2)))
          * Real.exp (H - E j + (((j : ℕ) : ℝ) - (i : ℕ)) * c)) :=
          mul_le_mul hl he (Real.exp_pos _).le (Nat.cast_nonneg n)
      _ = n * Real.exp (-(2 * ((n : ℝ) + 2)))
          * (1 * Real.exp (H - E j + (((j : ℕ) : ℝ) - (i : ℕ)) * c)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le

/-- Every zero `exp y`, `y ≥ 0`, is in the crossing range of a pair of neighbours in `S`. -/
theorem exists_cross (a E : Fin (n + 1) → ℝ) (H : ℝ)
    (ha : ∀ l, |a l| = Real.exp (H - E l)) (hE : ∀ l, 1 ≤ E l)
    (hne : ∀ i l, i ≠ l → E i ≠ E l)
    (hsep : ∀ i l, E i < E l → 8 * ((n : ℝ) + 2) ^ 3 * E i ≤ E l)
    (S : Finset (Fin (n + 1))) (hS : ∀ j, j ∈ S ↔ ∀ l, j < l → E j < E l)
    (y : ℝ) (hy0 : 0 ≤ y) (h0 : ∑ l : Fin (n + 1), a l * Real.exp y ^ (l : ℕ) = 0) :
    ∃ p ∈ nbrs S, Next E p.1 p.2 ∧ Cross E p.1 p.2 y := by
  classical
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnd : ∀ j : Fin (n + 1),
      ¬ ∀ l, l ≠ j → (n : ℝ) + 1 ≤ E l - E j + ((j : ℕ) - (l : ℕ) : ℝ) * y := by
    intro j hj
    have := sign_of_gap a E H y ha j hj
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  by_cases hex : (S.filter fun s => ((n : ℝ) + 2) * E s ≤ y).Nonempty
  swap
  · exfalso
    obtain ⟨T, -, hT⟩ := exists_min_image (univ : Finset (Fin (n + 1))) E ⟨0, mem_univ 0⟩
    have hT' : ∀ l, l ≠ T → E T < E l := fun l hl =>
      lt_of_le_of_ne (hT l (mem_univ l)) (hne _ _ hl.symm)
    have hTS : T ∈ S := (hS T).mpr fun l hl => hT' l hl.ne'
    have hyT : y ≤ ((n : ℝ) + 2) * E T := by
      by_contra hc
      exact hex ⟨T, mem_filter.mpr ⟨hTS, (not_le.mp hc).le⟩⟩
    refine hnd T fun l hl => ?_
    have := gap_after E hE T T l y hy0 hyT le_rfl (hsep _ _ (hT' l hl))
    linarith
  obtain ⟨i, hi, himax⟩ := exists_max_image _ (fun s : Fin (n + 1) => s) hex
  rw [mem_filter] at hi
  obtain ⟨hiS, hiy⟩ := hi
  have hi1 := hE i
  have hbefore : ∀ l, l < i → (n : ℝ) + 1 ≤ E l - E i + ((i : ℕ) - (l : ℕ) : ℝ) * y := by
    intro l hl
    have h1 : ((l : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hl
    have h2 : 1 * y ≤ (((i : ℕ) : ℝ) - (l : ℕ)) * y :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    have h3 : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * E i :=
      mul_le_mul_of_nonneg_left hi1 (by linarith)
    have := hE l
    linarith
  by_cases hlast : (univ.filter fun l => i < l).Nonempty
  swap
  · refine absurd (fun l hl => ?_) (hnd i)
    rcases lt_or_gt_of_ne hl with h | h
    · exact hbefore l h
    · exact absurd ⟨l, mem_filter.mpr ⟨mem_univ l, h⟩⟩ hlast
  obtain ⟨j, hj, hjmin⟩ := exists_min_image _ E hlast
  have hij : i < j := (mem_filter.mp hj).2
  have hjmin' : ∀ l, i < l → l ≠ j → E j < E l := fun l hl hlj =>
    lt_of_le_of_ne (hjmin l (mem_filter.mpr ⟨mem_univ l, hl⟩)) (hne _ _ hlj.symm)
  have hjS : j ∈ S := (hS j).mpr fun l hl => hjmin' l (hij.trans hl) hl.ne'
  have hEij : E i < E j := (hS i).mp hiS j hij
  have hyj : y ≤ ((n : ℝ) + 2) * E j := by
    by_contra hc
    exact absurd (himax j (mem_filter.mpr ⟨hjS, (not_le.mp hc).le⟩)) (not_le.mpr hij)
  refine ⟨(i, j), ?_, ⟨hij, hsep _ _ hEij, fun l hl hlj => hsep _ _ (hjmin' l hl hlj)⟩,
    hiy, hyj, ?_⟩
  · simp only [nbrs, mem_filter, mem_product]
    refine ⟨⟨hiS, hjS⟩, hij, fun m hm hmm => ?_⟩
    exact lt_asymm ((hS m).mp hm j hmm.2) (hjmin' m hmm.1 hmm.2.ne)
  · by_contra hc
    refine hnd i fun l hl => ?_
    rcases lt_or_gt_of_ne hl with h | h
    · exact hbefore l h
    · by_cases hlj : l = j
      · subst hlj
        simp only [not_le] at hc
        linarith
      · have := gap_after E hE i j l y hy0 hyj hEij.le (hsep _ _ (hjmin' l h hlj))
        linarith

/-- The zeros in `[1, ∞)` are at most the sign changes along the suffix minima. -/
theorem ncard_Ici_le (a E : Fin (n + 1) → ℝ) (H : ℝ)
    (ha : ∀ l, |a l| = Real.exp (H - E l)) (hE : ∀ l, 1 ≤ E l)
    (hne : ∀ i l, i ≠ l → E i ≠ E l)
    (hsep : ∀ i l, E i < E l → 8 * ((n : ℝ) + 2) ^ 3 * E i ≤ E l)
    (S : Finset (Fin (n + 1))) (hS : ∀ j, j ∈ S ↔ ∀ l, j < l → E j < E l) :
    (realZeros a ∩ Set.Ici 1).ncard ≤ signChanges S a := by
  classical
  have hz : ∀ x ∈ realZeros a ∩ Set.Ici 1,
      ∑ l : Fin (n + 1), a l * Real.exp (Real.log x) ^ (l : ℕ) = 0 := by
    intro x hx
    rw [Real.exp_log (lt_of_lt_of_le one_pos hx.2)]
    exact hx.1
  have hex : ∀ x : ℝ, ∃ p : Fin (n + 1) × Fin (n + 1), x ∈ realZeros a ∩ Set.Ici 1 →
      p ∈ nbrs S ∧ Next E p.1 p.2 ∧ Cross E p.1 p.2 (Real.log x) := by
    intro x
    by_cases hx : x ∈ realZeros a ∩ Set.Ici 1
    · obtain ⟨p, hp⟩ := exists_cross a E H ha hE hne hsep S hS (Real.log x)
        (Real.log_nonneg hx.2) (hz x hx)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(0, 0), fun h => absurd h hx⟩
  choose F hF using hex
  unfold signChanges
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn F ?_ ?_ (finite_toSet _)
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hF x hx
    rw [mem_coe, mem_filter]
    exact ⟨h1, neg_of_cross a E H ha hE _ _ h2 _ h3 (hz x hx)⟩
  · intro x hx x' hx' hxx
    obtain ⟨-, h2, h3⟩ := hF x hx
    obtain ⟨-, -, h3'⟩ := hF x' hx'
    rw [← hxx] at h3'
    have hp : 0 < x := lt_of_lt_of_le one_pos hx.2
    have hp' : 0 < x' := lt_of_lt_of_le one_pos hx'.2
    rcases lt_trichotomy x x' with h | h | h
    · exact (cross_unique a E H ha hE _ _ h2 _ _ h3 h3' (Real.log_lt_log hp h)
        (hz x hx) (hz x' hx')).elim
    · exact h
    · exact (cross_unique a E H ha hE _ _ h2 _ _ h3' h3 (Real.log_lt_log hp' h)
        (hz x' hx') (hz x hx)).elim

/-- The inverse of a nonzero zero is a zero of the reversed polynomial. -/
theorem inv_mem_realZeros_rev (a : Fin (n + 1) → ℝ) (x : ℝ) (hx : x ≠ 0) (h : x ∈ realZeros a) :
    x⁻¹ ∈ realZeros fun l => a (Fin.rev l) := by
  have h1 : ∀ l : Fin (n + 1), a (Fin.rev l) * x⁻¹ ^ (l : ℕ)
      = (a (Fin.rev l) * x ^ ((Fin.rev l : Fin (n + 1)) : ℕ)) * (x ^ n)⁻¹ := by
    intro l
    have h2 : ((Fin.rev l : Fin (n + 1)) : ℕ) + (l : ℕ) = n := by
      rw [Fin.val_rev]; have := l.isLt; omega
    have h3 : x ^ n = x ^ ((Fin.rev l : Fin (n + 1)) : ℕ) * x ^ (l : ℕ) := by rw [← pow_add, h2]
    rw [h3, inv_pow]
    field_simp
  change ∑ l : Fin (n + 1), a (Fin.rev l) * x⁻¹ ^ (l : ℕ) = 0
  simp only [h1]
  have h4 := Equiv.sum_comp Fin.revPerm (fun l : Fin (n + 1) => a l * x ^ (l : ℕ))
  simp only [Fin.revPerm_apply] at h4
  rw [← sum_mul, h4, show ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0 from h, zero_mul]

/-- The zeros in `(0, 1)` are at most the sign changes along the prefix minima. -/
theorem ncard_Ioo_le (a E : Fin (n + 1) → ℝ) (H : ℝ)
    (ha : ∀ l, |a l| = Real.exp (H - E l)) (hE : ∀ l, 1 ≤ E l)
    (hne : ∀ i l, i ≠ l → E i ≠ E l)
    (hsep : ∀ i l, E i < E l → 8 * ((n : ℝ) + 2) ^ 3 * E i ≤ E l)
    (P : Finset (Fin (n + 1))) (hP : ∀ j, j ∈ P ↔ ∀ l, l < j → E j < E l) :
    (realZeros a ∩ Set.Ioo 0 1).ncard ≤ signChanges P a := by
  classical
  let b : Fin (n + 1) → ℝ := fun l => a (Fin.rev l)
  let S : Finset (Fin (n + 1)) := univ.filter fun j => Fin.rev j ∈ P
  have hmem : ∀ j, j ∈ S ↔ Fin.rev j ∈ P := fun j => by simp [S]
  have hb : ∀ l, |b l| = Real.exp (H - E (Fin.rev l)) := fun l => ha _
  have hS : ∀ j, j ∈ S ↔ ∀ l, j < l → E (Fin.rev j) < E (Fin.rev l) := by
    intro j
    rw [hmem, hP]
    constructor
    · intro h l hl
      exact h _ (Fin.rev_lt_rev.mpr hl)
    · intro h l hl
      have := h (Fin.rev l) (Fin.rev_lt_rev.mp (by rwa [Fin.rev_rev]))
      rwa [Fin.rev_rev] at this
  have h1 := ncard_Ici_le b (fun l => E (Fin.rev l)) H hb (fun l => hE _)
    (fun i l hil => hne _ _ fun h => hil (Fin.rev_injective h)) (fun i l h => hsep _ _ h) S hS
  have hb0 : b 0 ≠ 0 := abs_pos.mp (by rw [hb]; exact Real.exp_pos _)
  have h2 : (realZeros a ∩ Set.Ioo 0 1).ncard ≤ (realZeros b ∩ Set.Ici 1).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun x => x⁻¹) ?_ (fun x _ y _ h => inv_injective h)
      ((realZeros_finite b 0 hb0).subset Set.inter_subset_left)
    intro x hx
    exact ⟨inv_mem_realZeros_rev a x hx.2.1.ne' hx.1, (one_le_inv₀ hx.2.1).mpr hx.2.2.le⟩
  have h3 : signChanges S b ≤ signChanges P a := by
    unfold signChanges
    refine card_le_card_of_injOn (fun p => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_
    · intro p hp
      simp only [nbrs, mem_coe, mem_filter, mem_product, hmem] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
      refine ⟨⟨⟨h2, h1⟩, Fin.rev_lt_rev.mpr h3, fun m hm hmm => ?_⟩, by rw [mul_comm]; exact h5⟩
      refine h4 (Fin.rev m) (by rwa [Fin.rev_rev]) ⟨?_, ?_⟩
      · exact Fin.rev_lt_rev.mp (by rw [Fin.rev_rev]; exact hmm.2)
      · exact Fin.rev_lt_rev.mp (by rw [Fin.rev_rev]; exact hmm.1)
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.rev_injective h.2) (Fin.rev_injective h.1)
  exact h2.trans (h1.trans h3)

/-- If all heights `E l` are widely separated, the real zeros are at most the sign changes along
the suffix minima `S` and the prefix minima `P` of `E`. With `signChanges_le_ncard` this is an
equality. -/
theorem ncard_le_signChanges (a E : Fin (n + 1) → ℝ) (H : ℝ)
    (ha : ∀ l, |a l| = Real.exp (H - E l)) (hE : ∀ l, 1 ≤ E l)
    (hne : ∀ i l, i ≠ l → E i ≠ E l)
    (hsep : ∀ i l, E i < E l → 8 * ((n : ℝ) + 2) ^ 3 * E i ≤ E l)
    (S P : Finset (Fin (n + 1)))
    (hS : ∀ j, j ∈ S ↔ ∀ l, j < l → E j < E l)
    (hP : ∀ j, j ∈ P ↔ ∀ l, l < j → E j < E l) :
    (realZeros a).ncard
      ≤ signChanges S a + signChanges S (alt a) + signChanges P a + signChanges P (alt a) := by
  have ha' : ∀ l, |alt a l| = Real.exp (H - E l) := by
    intro l
    rw [alt, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ha]
  have ha0 : a 0 ≠ 0 := abs_pos.mp (by rw [ha]; exact Real.exp_pos _)
  have hfin := realZeros_finite a 0 ha0
  have h1 := ncard_Ici_le a E H ha hE hne hsep S hS
  have h2 := ncard_Ici_le (alt a) E H ha' hE hne hsep S hS
  have h3 := ncard_Ioo_le a E H ha hE hne hsep P hP
  have h4 := ncard_Ioo_le (alt a) E H ha' hE hne hsep P hP
  rw [ncard_realZeros_alt] at h2 h4
  have hcover : realZeros a ⊆ (realZeros a ∩ Set.Ici 1) ∪ (realZeros a ∩ {x | -x ∈ Set.Ici (1 : ℝ)})
      ∪ (realZeros a ∩ Set.Ioo 0 1) ∪ (realZeros a ∩ {x | -x ∈ Set.Ioo (0 : ℝ) 1}) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply ha0
      have h : ∑ l : Fin (n + 1), a l * (0 : ℝ) ^ (l : ℕ) = 0 := hx
      rw [Fin.sum_univ_succ] at h
      simpa using h
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo, Set.mem_ofPred_eq, hx,
      true_and]
    rcases lt_or_gt_of_ne hx0 with h | h
    · rcases le_or_gt 1 (-x) with h' | h'
      · exact Or.inl (Or.inl (Or.inr h'))
      · exact Or.inr ⟨by linarith, h'⟩
    · rcases le_or_gt 1 x with h' | h'
      · exact Or.inl (Or.inl (Or.inl h'))
      · exact Or.inl (Or.inr ⟨h, h'⟩)
  have h5 := Set.ncard_le_ncard hcover (hfin.subset (by
    intro x hx
    rcases hx with ((hx | hx) | hx) | hx <;> exact hx.1))
  have u1 := Set.ncard_union_le ((realZeros a ∩ Set.Ici 1) ∪
    (realZeros a ∩ {x | -x ∈ Set.Ici (1 : ℝ)}) ∪ (realZeros a ∩ Set.Ioo 0 1))
    (realZeros a ∩ {x | -x ∈ Set.Ioo (0 : ℝ) 1})
  have u2 := Set.ncard_union_le ((realZeros a ∩ Set.Ici 1) ∪
    (realZeros a ∩ {x | -x ∈ Set.Ici (1 : ℝ)})) (realZeros a ∩ Set.Ioo 0 1)
  have u3 := Set.ncard_union_le (realZeros a ∩ Set.Ici 1)
    (realZeros a ∩ {x | -x ∈ Set.Ici (1 : ℝ)})
  omega

end Shepp
