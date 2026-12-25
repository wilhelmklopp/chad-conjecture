import Shepp.Ceiling.SharpLarge

/-!
# Few magnitudes: the increment itself

For at most 64 magnitudes `Fd` is compared with `1`, not with `Fc`.
-/

open MeasureTheory Finset

namespace Shepp

variable {n m : ℕ}

namespace Comparison

open Sharp SmallEntries

theorem Fd_le_walk {b : Fin (m + 1) → ℝ} (hb : Generic b) : Fd b ≤ walk (m + 1) := by
  classical
  refine le_trans ?_ (sum_infl_le_walk hb)
  unfold Fd infl
  refine sum_le_sum fun i _ => avgSign_mono fun e => ?_
  split_ifs
  · exact PD_le_one _
  · exact le_rfl

theorem Fd_smul {c : ℝ} (hc : 0 < c) (b : Fin (m + 1) → ℝ) : Fd (fun j => c * b j) = Fd b := by
  classical
  unfold Fd
  have h1 : ∀ i, others (fun j => c * b j) i = fun j => c * others b i j := fun i => rfl
  have h2 : ∀ i (e : Fin m → ℝ), (fun j => c * others b i j * e j)
      = fun j => c * (others b i j * e j) := fun i e => by funext j; ring
  simp only [h1, h2, PD_smul hc, lin_smul, abs_mul, abs_of_pos hc, mul_lt_mul_iff_right₀ hc]

/-- No signed magnitude is the mean of the others and itself. -/
theorem center_ne (hm : 2 ≤ m) {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1))
    (e : Fin m → Bool) (j : Fin m) :
    others b i j * sg (e j) - (∑ l, others b i l * sg (e l)) / m ≠ 0 := by
  have hM : (0 : ℝ) < m := by positivity
  intro h0
  have h := hb.2 (i.insertNth 0 fun l => (if e l then 1 else -1) * (if l = j then (m : ℤ) - 1 else -1)) ?_
  · apply h
    rw [Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have h1 : ∑ l, (((if e l then (1 : ℤ) else -1) * (if l = j then (m : ℤ) - 1 else -1) : ℤ) : ℝ)
        * b (i.succAbove l) = m * (others b i j * sg (e j)) - ∑ l, others b i l * sg (e l) := by
      have h2 : ∀ l, (((if e l then (1 : ℤ) else -1) * (if l = j then (m : ℤ) - 1 else -1) : ℤ) : ℝ)
          * b (i.succAbove l) = (if l = j then (m : ℝ) * (others b i l * sg (e l)) else 0)
            - others b i l * sg (e l) := by
        intro l
        by_cases hl : l = j <;> cases hel : e l <;> simp [hl, sg, others, hel] <;> ring_nf <;>
          simp_all <;> ring
      rw [sum_congr rfl fun l _ => h2 l, sum_sub_distrib]
      simp
    rw [h1]
    push_cast
    have : m * (others b i j * sg (e j) - (∑ l, others b i l * sg (e l)) / m) = 0 := by
      rw [h0, mul_zero]
    rw [mul_sub, mul_div_cancel₀ _ hM.ne'] at this
    linarith
  · intro hz
    have := congrFun hz (i.succAbove j)
    simp only [Fin.insertNth_apply_succAbove, Pi.zero_apply, if_true] at this
    split_ifs at this <;> omega

/-- The increment for normalised magnitudes. -/
theorem Fd_le_level_norm {b : Fin (n + 1 + 1 + 1) → ℝ} (hb : Generic b) (hnorm : ∑ j, b j ^ 2 = 1)
    {β u : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hβ : (77 / 50) ^ 2 ≤ β ^ 3 * ((n : ℝ) + 3)) (hu0 : 0 ≤ u)
    (hu : (77 / 50) ^ 2 + (1 + 1 / ((n : ℝ) + 2)) * (1 - β) ^ 2 ≤ u ^ 2) :
    Fd b ≤ u + β * walk (n + 1 + 1 + 1) := by
  classical
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have eN : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have key : ∀ i, (avgSign fun e => if |lin (others b i) e| < b i then
      PD (fun j => others b i j * e j) else 0) ≤ (b i * u + β) * infl b i := by
    intro i
    rw [infl, ← avgSign_mul_left]
    refine avgSign_mono fun e => ?_
    split_ifs with he
    swap
    · simp
    rw [mul_one]
    obtain ⟨hvne, hvabs, hsq⟩ := signed_facts hb hnorm i e
    set v : Fin (n + 1 + 1) → ℝ := fun j => others b i j * sg (e j) with hv
    have hbi := hb.1 i
    have hT1 : |∑ j, v j| < b i := he
    set h := |∑ j, v j| with hh
    have h0 : 0 ≤ h := abs_nonneg _
    have hTsq : (∑ j, v j) ^ 2 = h ^ 2 := (sq_abs _).symm
    have hh2 : h ^ 2 ≤ b i ^ 2 := pow_le_pow_left₀ h0 hT1.le 2
    set w : Fin (n + 1 + 1) → ℝ := fun j => v j - (∑ l, v l) / ((n : ℝ) + 2) with hw
    have hwne : ∀ j, w j ≠ 0 := by
      intro j
      have := center_ne (m := n + 1 + 1) (by omega) hb i e j
      rw [eN] at this
      exact this
    have hw0 : ∑ j, w j = 0 := by
      rw [hw, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, eN]
      field_simp; ring
    have hw2 : ∑ j, w j ^ 2 = 1 - b i ^ 2 - h ^ 2 / ((n : ℝ) + 2) := by
      have e1 : ∀ j, w j ^ 2 = v j ^ 2 - 2 * ((∑ l, v l) / ((n : ℝ) + 2)) * v j
          + ((∑ l, v l) / ((n : ℝ) + 2)) ^ 2 := fun j => by rw [hw]; ring
      simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, eN]
      rw [show ∑ j, v j ^ 2 = 1 - b i ^ 2 from hsq, ← hTsq]
      field_simp; ring
    set S := ∑ j, w j ^ 2 with hS
    have hS0 : 0 < S := sum_pos (fun j _ => by have := hwne j; positivity) univ_nonempty
    have hsS : 0 < √S := Real.sqrt_pos.2 hS0
    have hsS2 : √S ^ 2 = S := Real.sq_sqrt hS0.le
    have hlinw : ∀ σ : Equiv.Perm (Fin (n + 1 + 1)), lin v (wt σ) = lin w (wt σ) := by
      intro σ
      unfold lin
      rw [hw]
      simp only [sub_mul, sum_sub_distrib]
      rw [← mul_sum, sum_wt, mul_zero, sub_zero]
    have hdw : ∀ x, dens (fun j => |w j|) x * √S ≤ 77 / 100 := by
      intro x
      have := dens_le_77 (b := fun j => |w j|) (fun j => abs_pos.2 (hwne j)) x
      simpa only [sq_abs] using this
    have h1 := Coupling.interval_le_sharp w hwne (D := 77 / 100) (q := β / (77 / 50)) hdw
      (by positivity) (by
        rw [hw0, ← hS]
        have e2 : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
        rw [e2]
        have e3 : 2 * (77 / 100) * (β / (77 / 50)) ^ 3 * (S * ((n : ℝ) + 3))
            = S * (β ^ 3 * ((n : ℝ) + 3) / (77 / 50) ^ 2) := by ring
        rw [e3]
        have : 1 ≤ β ^ 3 * ((n : ℝ) + 3) / (77 / 50) ^ 2 := by
          rw [le_div_iff₀ (by norm_num)]; linarith
        nlinarith) (-h) h
    have hP : PD v ≤ avgPerm (fun σ => if -h ≤ lin w (wt σ) ∧ lin w (wt σ) ≤ h then 1 else 0) := by
      unfold PD
      refine Insertion.avgPerm_mono fun σ => ?_
      rw [hlinw, ← hh]
      by_cases h5 : |lin w (wt σ)| < h
      · rw [ite_eq_left h5, ite_eq_left (abs_le.1 h5.le)]
      · rw [ite_eq_right h5]; split_ifs <;> norm_num
    have hC : (cube (n + 1 + 1)).real {u | -h ≤ lin w u ∧ lin w u ≤ h}
        ≤ 2 * h * dens (fun j => |w j|) 0 := by
      refine le_trans (le_of_eq ?_) (real_abs_le_le (b := fun j => |w j|)
        (fun j => abs_pos.2 (hwne j)) h0)
      have h2 : ∀ t : ℝ, (cube (n + 1 + 1)).real {u | |lin w u| ≤ t}
          = (cube (n + 1 + 1)).real {u | |lin (fun j => |w j|) u| ≤ t} := by
        intro t
        have hms : MeasurableSet {u : Fin (n + 1 + 1) → ℝ | |lin (fun j => |w j|) u| ≤ t} :=
          measurableSet_le (measurable_abs.comp (measurable_lin _)) measurable_const
        rw [measureReal_def, measureReal_def, ← (mp_sign w).measure_preimage hms.nullMeasurableSet]
        congr 2
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, lin_abs_sign]
      rw [← h2]
      simp only [abs_le]
    have e4 : 2 * (77 / 100) * (β / (77 / 50)) = β := by ring
    rw [e4] at h1
    set P := PD v with hPdef
    have hP1 : P ≤ 1 := PD_le_one _
    have h3 : (P - β) * √S ≤ 77 / 50 * h := by
      have h4 : P - β ≤ 2 * h * dens (fun j => |w j|) 0 := by linarith
      calc (P - β) * √S ≤ 2 * h * dens (fun j => |w j|) 0 * √S :=
            mul_le_mul_of_nonneg_right h4 hsS.le
        _ = 2 * h * (dens (fun j => |w j|) 0 * √S) := by ring
        _ ≤ 2 * h * (77 / 100) := mul_le_mul_of_nonneg_left (hdw 0) (by positivity)
        _ = _ := by ring
    have goal : P - β ≤ b i * u := by
      rcases le_or_gt (P - β) 0 with h4 | h4
      · exact h4.trans (by positivity)
      refine (pow_le_pow_iff_left₀ h4.le (by positivity) two_ne_zero).1 ?_
      have h5 : (P - β) ^ 2 * S ≤ (77 / 50) ^ 2 * b i ^ 2 := by
        have h6 : ((P - β) * √S) ^ 2 ≤ (77 / 50 * h) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        rw [mul_pow, hsS2] at h6
        refine h6.trans ?_
        rw [mul_pow]; gcongr
      have h7 : (P - β) ^ 2 ≤ (1 - β) ^ 2 := pow_le_pow_left₀ h4.le (by linarith) 2
      have h8 : 1 ≤ S + (1 + 1 / ((n : ℝ) + 2)) * b i ^ 2 := by
        rw [hw2]
        have : h ^ 2 / ((n : ℝ) + 2) ≤ b i ^ 2 / ((n : ℝ) + 2) := by gcongr
        have e5 : (1 + 1 / ((n : ℝ) + 2)) * b i ^ 2 = b i ^ 2 + b i ^ 2 / ((n : ℝ) + 2) := by ring
        rw [e5]; linarith
      have hcb : 0 ≤ (1 + 1 / ((n : ℝ) + 2)) * b i ^ 2 := by positivity
      calc (P - β) ^ 2 = (P - β) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (P - β) ^ 2 * (S + (1 + 1 / ((n : ℝ) + 2)) * b i ^ 2) :=
            mul_le_mul_of_nonneg_left h8 (sq_nonneg _)
        _ = (P - β) ^ 2 * S + (P - β) ^ 2 * ((1 + 1 / ((n : ℝ) + 2)) * b i ^ 2) := by ring
        _ ≤ (77 / 50) ^ 2 * b i ^ 2 + (1 - β) ^ 2 * ((1 + 1 / ((n : ℝ) + 2)) * b i ^ 2) :=
            add_le_add h5 (mul_le_mul_of_nonneg_right h7 hcb)
        _ = ((77 / 50) ^ 2 + (1 + 1 / ((n : ℝ) + 2)) * (1 - β) ^ 2) * b i ^ 2 := by ring
        _ ≤ u ^ 2 * b i ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
        _ = _ := by ring
    linarith
  unfold Fd
  refine (sum_le_sum fun i _ => key i).trans ?_
  have e : ∑ i, (b i * u + β) * infl b i = u * ∑ i, b i * infl b i + β * ∑ i, infl b i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  have h1 := sum_mul_infl_le hb univ hnorm.le
  rw [Real.sqrt_one] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hu0
  have h3 := mul_le_mul_of_nonneg_left (sum_infl_le_walk hb) hβ0.le
  linarith

/-- A generic set of magnitudes can be normalised. -/
theorem exists_norm {b : Fin (m + 1) → ℝ} (hb : Generic b) :
    ∃ c : ℝ, 0 < c ∧ Generic (fun j => c * b j) ∧ ∑ j, (c * b j) ^ 2 = 1 := by
  have hs : 0 < ∑ j, b j ^ 2 := sum_pos (fun j _ => pow_pos (hb.1 j) 2) univ_nonempty
  have hc : 0 < (√(∑ j, b j ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hs)
  refine ⟨_, hc, generic_smul hc hb, ?_⟩
  simp only [mul_pow]
  rw [← mul_sum, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']

theorem Fd_le_level {b : Fin (n + 1 + 1 + 1) → ℝ} (hb : Generic b)
    {β u : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hβ : (77 / 50) ^ 2 ≤ β ^ 3 * ((n : ℝ) + 3)) (hu0 : 0 ≤ u)
    (hu : (77 / 50) ^ 2 + (1 + 1 / ((n : ℝ) + 2)) * (1 - β) ^ 2 ≤ u ^ 2) :
    Fd b ≤ u + β * walk (n + 1 + 1 + 1) := by
  obtain ⟨c, hc, h1, h2⟩ := exists_norm hb
  rw [← Fd_smul hc b]
  exact Fd_le_level_norm h1 h2 hβ0 hβ1 hβ hu0 hu

end Comparison

end Shepp
