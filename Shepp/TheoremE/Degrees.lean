import Shepp.Law
import Shepp.RecordsUpper

/-!
# The degrees of the lower limit, and the probabilities at these degrees

At the degree `low k = 8 * deg k ^ 2 * log₂ (deg k)` the block `k + 1` has about `4 * log₂ (deg k)`
places. The mean number of records with value at most `q` among `m + 1` places is at most
`4 * log (1 + (m + 1) * q)`.
-/

open MeasureTheory Finset

namespace Shepp.Lower

variable {m : ℕ}

/-- The degrees: `deg k = 2 ^ L` with `L = (k + 1) * expo k`. -/
def low (k : ℕ) : ℕ := 8 * deg k ^ 2 * ((k + 1) * expo k)

theorem two_le_L {k : ℕ} (hk : 1 ≤ k) : 2 ≤ (k + 1) * expo k := by
  have := le_expo k
  calc 2 = 2 * 1 := rfl
    _ ≤ (k + 1) * expo k := Nat.mul_le_mul (by omega) (by omega)

theorem deg_mono : Monotone deg := fun a b hab => by
  unfold deg
  exact Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul (by omega) (expo_strictMono.monotone hab))

theorem deg_lt_succ (k : ℕ) : deg k < deg (k + 1) := by
  unfold deg
  refine Nat.pow_lt_pow_right (by norm_num) ?_
  have := expo_lt_succ k
  calc (k + 1) * expo k < (k + 1) * expo (k + 1) := Nat.mul_lt_mul_of_pos_left this (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem slope_mono : Monotone slope := fun a b hab => by
  unfold slope
  have : (deg a : ℝ) ≤ deg b := by exact_mod_cast deg_mono hab
  gcongr

/-- **G5.** -/
theorem low_le (k : ℕ) (hk : 1 ≤ k) : 256 ≤ low k ∧ deg k ≤ low k ∧ low k ≤ deg (k + 1) ∧
    low k * cut (k + 1) = 4 * ((k + 1) * expo k : ℕ) := by
  have hL := two_le_L hk
  have hn : 4 ≤ deg k := by
    unfold deg
    calc 4 = 2 ^ 2 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hL
  have hn2 : 4 * deg k ≤ deg k ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold low
    calc 256 = 8 * 16 * 2 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hL
  · unfold low
    calc deg k ≤ 8 * deg k ^ 2 * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · have h1 : (k + 1) * expo k ≤ 2 ^ ((k + 1) * expo k) := Nat.lt_two_pow_self.le
    have h2 : expo (k + 1) = 2 * ((k + 1) * expo k) + 1 := by
      show 2 * (k + 1) * expo k + 1 = _
      ring
    unfold low deg
    rw [h2]
    generalize (k + 1) * expo k = L at *
    calc 8 * (2 ^ L) ^ 2 * L ≤ 8 * (2 ^ L) ^ 2 * 2 ^ L := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (3 * L + 3) := by rw [pow_add, mul_comm 3 L, pow_mul]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  · rw [cut_succ]
    have h0 : (deg k : ℝ) ≠ 0 := by
      have := one_le_deg k
      positivity
    unfold low
    push_cast
    field_simp
    ring

/-- **G6.** -/
theorem height_le (k : ℕ) : height k ≤ Real.exp (slope (k + 1)) := by
  induction k with
  | zero => exact (Real.exp_pos _).le
  | succ k ih =>
    show height k + ((deg (k + 1) : ℝ) + 2) ^ 2 * Real.exp (slope (k + 1)) ≤ _
    have h1 : (deg (k + 1) : ℝ) + 1 ≤ deg (k + 1 + 1) := by exact_mod_cast deg_lt_succ (k + 1)
    have h0 : (0 : ℝ) ≤ deg (k + 1) := Nat.cast_nonneg _
    have h2 : slope (k + 1) + ((deg (k + 1) : ℝ) + 2) ^ 2 ≤ slope (k + 1 + 1) := by
      unfold slope
      have h3 : ((deg (k + 1) : ℝ) + 2 + 1) ^ 5 ≤ ((deg (k + 1 + 1) : ℝ) + 2) ^ 5 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 5
      refine le_trans ?_ h3
      have hx : 0 ≤ (deg (k + 1) : ℝ) + 2 := by linarith
      generalize (deg (k + 1) : ℝ) + 2 = x at *
      have : 0 ≤ 5 * x ^ 4 + 10 * x ^ 3 + 9 * x ^ 2 + 5 * x + 1 := by positivity
      nlinarith
    calc _ ≤ Real.exp (slope (k + 1)) * (((deg (k + 1) : ℝ) + 2) ^ 2 + 1) := by linarith
      _ ≤ Real.exp (slope (k + 1)) * Real.exp (((deg (k + 1) : ℝ) + 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (slope (k + 1) + ((deg (k + 1) : ℝ) + 2) ^ 2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 h2

/-! ### The number of records -/

theorem sum_min_le {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    ∑ s ∈ range N, min q (1 / ((s : ℝ) + 1)) ≤ 2 * Real.log (1 + N * q) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h0 : 0 < 1 + (N : ℝ) * q := by positivity
    have h1 : 0 < 1 + ((N : ℝ) + 1) * q := by positivity
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos h1 h0)
    rw [Real.log_div h1.ne' h0.ne', inv_div] at h2
    have h3 : 1 - (1 + (N : ℝ) * q) / (1 + ((N : ℝ) + 1) * q) = q / (1 + ((N : ℝ) + 1) * q) := by
      field_simp
      ring
    have h4 : min q (1 / ((N : ℝ) + 1)) ≤ 2 * (q / (1 + ((N : ℝ) + 1) * q)) := by
      rw [← mul_div_assoc, le_div_iff₀ h1]
      rcases le_total (((N : ℝ) + 1) * q) 1 with h | h
      · calc _ ≤ q * (1 + ((N : ℝ) + 1) * q) := mul_le_mul_of_nonneg_right (min_le_left _ _) h1.le
          _ ≤ q * 2 := mul_le_mul_of_nonneg_left (by linarith) hq
          _ = _ := by ring
      · calc _ ≤ 1 / ((N : ℝ) + 1) * (1 + ((N : ℝ) + 1) * q) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) h1.le
          _ ≤ 1 / ((N : ℝ) + 1) * (2 * (((N : ℝ) + 1) * q)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by field_simp
    push_cast
    linarith

theorem unif_eval_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (l : Fin (m + 1)) :
    (Measure.pi fun _ : Fin (m + 1) => unif).real {u | |u l| ≤ q} = q := by
  have := (measurePreserving_eval (fun _ : Fin (m + 1) => unif) l).measureReal_preimage
    (s := {x | |x| ≤ q}) (measurableSet_le measurable_abs measurable_const).nullMeasurableSet
  rw [unif_real_abs_le h0 h1] at this
  exact this

theorem integral_card_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (S : (Fin (m + 1) → ℝ) → Finset (Fin (m + 1))) (W : Fin (m + 1) → Finset (Fin (m + 1)))
    (hW : ∀ j, j ∈ W j) (hS : ∀ j u, j ∈ S u ↔ u ∈ recSet q (W j) j)
    (e : Equiv.Perm (Fin (m + 1))) (hcard : ∀ j, #(W j) = (e j : ℕ) + 1) :
    Integrable (fun u => (#(S u) : ℝ)) (Measure.pi fun _ : Fin (m + 1) => unif) ∧
    ∫ u, (#(S u) : ℝ) ∂(Measure.pi fun _ : Fin (m + 1) => unif)
      ≤ 2 * Real.log (1 + (m + 1) * q) := by
  have hSset : ∀ j, {v | j ∈ S v} = recSet q (W j) j := fun j => Set.ext fun u => hS j u
  have hSm : ∀ j, MeasurableSet {u | j ∈ S u} := fun j => by
    rw [hSset]; exact measurableSet_recSet q _ j
  refine ⟨integrable_card _ S hSm, ?_⟩
  have h := setIntegral_card (Measure.pi fun _ : Fin (m + 1) => unif) S hSm Set.univ
  rw [Measure.restrict_univ] at h
  rw [h]
  have h2 := sum_min_le h0 (m + 1)
  push_cast at h2
  refine le_trans ?_ h2
  rw [← Fin.sum_univ_eq_sum_range (fun s => min q (1 / ((s : ℝ) + 1))),
    ← Equiv.sum_comp e (fun j => min q (1 / (((j : ℕ) : ℝ) + 1)))]
  refine sum_le_sum fun j _ => le_min ?_ ?_
  · rw [← unif_eval_le (m := m) h0 h1 j, hSset]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro u ⟨-, hu⟩
    exact hu.1
  · have h := card_mul_measureReal_recSet_le unif (q := q) Set.univ MeasurableSet.univ
      (fun _ _ _ => Set.mem_univ _) (W j) (hW j)
    rw [hcard] at h
    push_cast at h
    rw [hSset, le_div_iff₀ (by positivity), mul_comm]
    exact h

/-- **G8**, suffix minima. -/
theorem integral_card_suf_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Integrable (fun u => (#(suf q u) : ℝ)) (Measure.pi fun _ : Fin (m + 1) => unif) ∧
    ∫ u, (#(suf q u) : ℝ) ∂(Measure.pi fun _ : Fin (m + 1) => unif)
      ≤ 2 * Real.log (1 + (m + 1) * q) := by
  refine integral_card_le h0 h1 (suf q) (fun j => Ici j) (fun j => by simp) ?_ Fin.revPerm
    (fun j => by rw [Fin.card_Ici, Fin.revPerm_apply, Fin.val_rev]; omega)
  intro j u
  simp only [suf, recSet, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_Ici]
  exact and_congr_right fun _ => ⟨fun h l hl hne => h l (lt_of_le_of_ne hl (Ne.symm hne)),
    fun h l hl => h l hl.le hl.ne'⟩

/-- **G8**, prefix minima. -/
theorem integral_card_pre_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Integrable (fun u => (#(pre q u) : ℝ)) (Measure.pi fun _ : Fin (m + 1) => unif) ∧
    ∫ u, (#(pre q u) : ℝ) ∂(Measure.pi fun _ : Fin (m + 1) => unif)
      ≤ 2 * Real.log (1 + (m + 1) * q) := by
  refine integral_card_le h0 h1 (pre q) (fun j => Iic j) (fun j => by simp) ?_ (Equiv.refl _)
    (fun j => by rw [Fin.card_Iic]; rfl)
  intro j u
  simp only [pre, recSet, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_Iic]
  exact and_congr_right fun _ => ⟨fun h l hl hne => h l (lt_of_le_of_ne hl hne),
    fun h l hl => h l hl.le hl.ne⟩

/-! ### The bad event -/

theorem low_le_exp (k : ℕ) :
    (low k : ℝ) ≤ 8 * Real.exp (4 * ((k + 1) * expo k : ℕ)) := by
  unfold low deg
  generalize (k + 1) * expo k = L
  push_cast
  have h1 : (2 : ℝ) ^ L ≤ Real.exp L := by
    have h2 := Real.add_one_le_exp (1 : ℝ)
    calc (2 : ℝ) ^ L ≤ Real.exp 1 ^ L := pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ = Real.exp L := by rw [← Real.exp_natCast_mul, mul_one]
  have h2 : (L : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L : ℝ)]
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h3 : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp hL
  have h4 : Real.exp (4 * (L : ℝ)) = Real.exp L ^ 2 * Real.exp L * Real.exp L := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have h5 : ((2 : ℝ) ^ L) ^ 2 * L ≤ Real.exp L ^ 2 * Real.exp L :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) h2 hL (by positivity)
  have h6 : Real.exp L ^ 2 * Real.exp L * 1 ≤ Real.exp L ^ 2 * Real.exp L * Real.exp L :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [h4]
  linarith

/-- The event on which the zeros are counted: `good`, and some place is in block `k + 1`. -/
noncomputable def ev (k : ℕ) : Set (Fin (low k + 1) → ℝ) :=
  good (low k) (cut (k + 2)) (1 / (low k : ℝ) ^ 4) ∩ {u | ∃ l, |u l| ≤ cut (k + 1)}

theorem measurableSet_ev (k : ℕ) : MeasurableSet (ev k) := by
  refine (measurableSet_good _ _).inter ?_
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun l => measurableSet_le
    (measurable_abs.comp (measurable_pi_apply l)) measurable_const

/-- **G9.** -/
theorem prob_bad (k : ℕ) (hk : 1 ≤ k) :
    low k * (Measure.pi fun _ : Fin (low k + 1) => unif).real (ev k)ᶜ ≤ 17 := by
  obtain ⟨h256, -, hdeg, hmq⟩ := low_le k hk
  have hexp := low_le_exp k
  have hq0 := (cut_pos (k + 1)).le
  have hq1 := cut_le_one (k + 1)
  have hm : (256 : ℝ) ≤ low k := by exact_mod_cast h256
  have hdeg' : (low k : ℝ) ≤ deg (k + 1) := by exact_mod_cast hdeg
  have hc : cut (k + 2) ≤ 1 / (2 * (low k : ℝ) ^ 2) := by
    rw [show k + 2 = k + 1 + 1 from rfl, cut_succ]
    gcongr
  have h1 := prob_good_compl (n := low k) (cut_pos (k + 2)).le (cut_le_one (k + 2))
    (δ := 1 / (low k : ℝ) ^ 4) (by positivity)
  have h2 := measureReal_all_gt (n := low k) unif (unif_real_abs_le hq0 hq1) univ
  rw [card_univ, Fintype.card_fin] at h2
  have hsub : (ev k)ᶜ ⊆ (good (low k) (cut (k + 2)) (1 / (low k : ℝ) ^ 4))ᶜ
      ∪ {u | ∃ l ∈ (univ : Finset (Fin (low k + 1))), |u l| ≤ cut (k + 1)}ᶜ := by
    intro u hu
    by_cases h : u ∈ good (low k) (cut (k + 2)) (1 / (low k : ℝ) ^ 4)
    · right
      rintro ⟨l, -, hl⟩
      exact hu ⟨h, l, hl⟩
    · left; exact h
  have h3 := (measureReal_mono (μ := Measure.pi fun _ : Fin (low k + 1) => unif) hsub
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [h2] at h3
  have h4 : (low k : ℝ) * (1 - cut (k + 1)) ^ (low k + 1) ≤ 8 := by
    have e1 : (1 - cut (k + 1)) ^ (low k + 1) ≤ (1 - cut (k + 1)) ^ low k :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ _)
    have e2 : (1 - cut (k + 1)) ^ low k ≤ Real.exp (-cut (k + 1)) ^ low k :=
      pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
    have e3 : Real.exp (-cut (k + 1)) ^ low k = Real.exp (-(4 * ((k + 1) * expo k : ℕ))) := by
      rw [← Real.exp_natCast_mul, ← hmq]; congr 1; ring
    calc _ ≤ 8 * Real.exp (4 * ((k + 1) * expo k : ℕ)) * Real.exp (-(4 * ((k + 1) * expo k : ℕ))) :=
          mul_le_mul hexp ((e1.trans e2).trans e3.le) (pow_nonneg (by linarith) _) (by positivity)
      _ = 8 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  generalize (low k : ℝ) = x at *
  have hx : 0 < x := by linarith
  have h5 : x * ((x + 1) * cut (k + 2)) ≤ 1 := by
    calc _ ≤ x * ((x + 1) * (1 / (2 * x ^ 2))) := by gcongr
      _ = (x + 1) / (2 * x) := by field_simp
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h6 : x * (2 * (x + 1) ^ 2 * (1 / x ^ 4)) ≤ 1 := by
    have e : x * (2 * (x + 1) ^ 2 * (1 / x ^ 4)) = 2 * (x + 1) ^ 2 / x ^ 3 := by field_simp
    rw [e, div_le_one (by positivity)]
    have : 0 ≤ x ^ 2 * (x - 8) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h7 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left h1 _)) hx.le
  linarith

end Shepp.Lower
