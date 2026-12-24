import Shepp.Main
import Shepp.Ceiling.Reduction
import Shepp.Ceiling.Increment
import Shepp.Ceiling.Key
import Shepp.Ceiling.Continuous
import Shepp.Ceiling.Comparison

/-!
# The upper bound

For every symmetric law without atoms `E N_n ≤ 2 (1/2 + 1/3 + … + 1/(n+1)) + C` with one absolute
constant `C`. Together with Theorem S: the largest possible value of `limsup E N_n / log n` for these
laws is `2`.
-/

open MeasureTheory Finset Filter

namespace Shepp

variable {m N : ℕ}

theorem generic_others {b : Fin (m + 1) → ℝ} (hb : Generic b) (i : Fin (m + 1)) :
    Generic (others b i) := by
  refine ⟨fun j => hb.1 _, fun c hc h => ?_⟩
  refine hb.2 (i.insertNth 0 c) ?_ ?_
  · intro h0
    apply hc
    funext j
    have := congrFun h0 (i.succAbove j)
    simpa using this
  · rw [Fin.sum_univ_succAbove _ i]
    simpa [others] using h

theorem exceed_nonneg (b : Fin N → ℝ) : 0 ≤ exceed b := by
  unfold exceed avgSign
  exact div_nonneg (sum_nonneg fun _ _ => measureReal_nonneg) (by positivity)

theorem exceed_le_one (b : Fin N → ℝ) : exceed b ≤ 1 := by
  rw [← Comparison.avgSign_const (m := N) 1]
  exact Comparison.avgSign_mono fun _ => measureReal_le_one

theorem meanPass_one (b : Fin 1 → ℝ) : meanPass b = 0 := by
  have h : ∀ v : Fin 1 → ℝ, passages v = 0 := by
    intro v
    unfold passages pos
    simp [Finset.filter_eq_empty_iff, mul_self_nonneg]
  simp [meanPass, h, avgPerm, avgSign]

/-- The mean number of passages, by adding the kicks one at a time. -/
theorem meanPass_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (m : ℕ) (b : Fin (m + 1) → ℝ), 1 ≤ m → Generic b →
      Fd b ≤ Fc b + C * (m : ℝ) ^ (-(1 / 24) : ℝ)) (m : ℕ) :
    ∀ b : Fin (m + 1) → ℝ, Generic b →
      2 * meanPass b ≤ ∑ s ∈ range (m + 1), 1 / ((s : ℝ) + 1) - 1 + 2 * exceed b
        + C * ∑ s ∈ range m, ((s : ℝ) + 1) ^ (-(25 / 24) : ℝ) := by
  induction m with
  | zero =>
    intro b _
    rw [meanPass_one]
    have := exceed_nonneg b
    simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty]
    norm_num
    exact this
  | succ m ih =>
    intro b hb
    have hm : 1 ≤ m + 1 := by omega
    have h1 := meanPass_succ hm b hb
    have h2 := hC (m + 1) b hm hb
    have h3 := Fc_eq hm hb
    have h4 := key_inequality hm hb.1
    have h5 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 2)))) =>
      ih (others b i) (generic_others hb i)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      at h5
    push_cast at h1 h2 h3 h5
    set P := meanPass b
    set Q := ∑ i, meanPass (others b i)
    set E := ∑ i, exceed (others b i)
    set H := ∑ s ∈ range (m + 1), 1 / ((s : ℝ) + 1) with hH
    set R := ∑ s ∈ range m, ((s : ℝ) + 1) ^ (-(25 / 24) : ℝ) with hR
    rw [sum_range_succ, ← hH, sum_range_succ _ m, ← hR]
    have hk : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hpow : ((m : ℝ) + 1) ^ (-(1 / 24) : ℝ) / ((m : ℝ) + 1 + 1)
        ≤ ((m : ℝ) + 1) ^ (-(25 / 24) : ℝ) := by
      have e : ((m : ℝ) + 1) ^ (-(25 / 24) : ℝ) = ((m : ℝ) + 1) ^ (-(1 / 24) : ℝ) / ((m : ℝ) + 1) := by
        rw [show (-(25 / 24) : ℝ) = -(1 / 24) - 1 by norm_num, Real.rpow_sub_one hk.ne']
      rw [e]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hk.le _) hk (by linarith)
    have hpow' := mul_le_mul_of_nonneg_left hpow hC0
    have hP : 2 * P * ((m : ℝ) + 1 + 1) = 2 * Q + Fd b := by
      rw [h1]; field_simp
    have hmain : 2 * P * ((m : ℝ) + 1 + 1)
        ≤ (H - 1 + 1 / ((m : ℝ) + 1 + 1) + 2 * exceed b + C * R
          + C * (((m : ℝ) + 1) ^ (-(1 / 24) : ℝ) / ((m : ℝ) + 1 + 1))) * ((m : ℝ) + 1 + 1) := by
      have e : (H - 1 + 1 / ((m : ℝ) + 1 + 1) + 2 * exceed b + C * R
          + C * (((m : ℝ) + 1) ^ (-(1 / 24) : ℝ) / ((m : ℝ) + 1 + 1))) * ((m : ℝ) + 1 + 1)
          = ((m : ℝ) + 1 + 1) * (H - 1) + 1 + 2 * (((m : ℝ) + 1 + 1) * exceed b)
            + ((m : ℝ) + 1 + 1) * (C * R) + C * ((m : ℝ) + 1) ^ (-(1 / 24) : ℝ) := by
        field_simp
      rw [e, hP]
      linarith
    have := le_of_mul_le_mul_right hmain hk2
    push_cast
    linarith

/-- **The harmonic ceiling.** There is an absolute constant `C` such that for every symmetric law
without atoms and every `n ≥ 1`, `E N_n ≤ 2 (1/2 + 1/3 + … + 1/(n+1)) + C`. -/
theorem exists_harmonic_ceiling : ∃ C : ℝ, ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ x, μ {x} = 0) →
    μ.map (fun x => -x) = μ → ∀ n : ℕ, 1 ≤ n →
    expectedZeros μ n ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) + C := by
  obtain ⟨C, hC⟩ := exists_comparison
  have hC' : ∀ (m : ℕ) (b : Fin (m + 1) → ℝ), 1 ≤ m → Generic b →
      Fd b ≤ Fc b + |C| * (m : ℝ) ^ (-(1 / 24) : ℝ) := fun m b hm hb =>
    (hC m b hm hb).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have hsum : Summable fun s : ℕ => ((s : ℝ) + 1) ^ (-(25 / 24) : ℝ) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2
      (by norm_num : (-(25 / 24) : ℝ) < -1))
    simpa using h
  set R := ∑' s : ℕ, ((s : ℝ) + 1) ^ (-(25 / 24) : ℝ)
  refine ⟨2 * (2 + |C| * R), fun μ _ hatom hsymm n _ => ?_⟩
  have : NullSingletonClass μ := ⟨hatom⟩
  set H := ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1)
  have h := expectedZeros_le (n := n) μ hsymm (c := (H - 1 + 2 + |C| * R) / 2) fun b hb => by
    have h1 := meanPass_le (abs_nonneg C) hC' n b hb
    have h2 := exceed_le_one b
    have h3 : ∑ s ∈ range n, ((s : ℝ) + 1) ^ (-(25 / 24) : ℝ) ≤ R :=
      hsum.sum_le_tsum _ fun s _ => Real.rpow_nonneg (by positivity) _
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
    linarith
  linarith

/-- For a symmetric law without atoms `limsup E N_n / log n ≤ 2`. -/
theorem limsup_le_two (μ : Measure ℝ) [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0)
    (hsymm : μ.map (fun x => -x) = μ) :
    limsup (fun n : ℕ => ((expectedZeros μ n / Real.log n : ℝ) : EReal)) atTop ≤ 2 := by
  obtain ⟨C, hC⟩ := exists_harmonic_ceiling
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => ((2 + (2 + |C|) / Real.log n : ℝ) : EReal)) atTop
      (nhds ((2 : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    simpa using (hlog.const_div_atTop (2 + |C|)).const_add 2
  refine (limsup_le_limsup ?_).trans hlim.limsup_eq.le
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  refine EReal.coe_le_coe_iff.2 ?_
  have hn0 : (0 : ℝ) < n := by positivity
  have h1 := hC μ inferInstance hatom hsymm n (by omega)
  have h2 : ∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) ≤ 1 + Real.log n + 1 := by
    have h := harmonic_le_one_add_log n
    rw [harmonic] at h
    push_cast at h
    rw [sum_range_succ]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    simp only [one_div] at this ⊢
    linarith
  rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
  linarith [le_abs_self C]

/-- **The best constant is 2.** Among symmetric probability laws without atoms, the largest value of
`limsup E N_n / log n` is `2`. -/
theorem isGreatest_limsup :
    IsGreatest {L : EReal | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ x, μ {x} = 0) ∧
      μ.map (fun x => -x) = μ ∧
      L = limsup (fun n : ℕ => ((expectedZeros μ n / Real.log n : ℝ) : EReal)) atTop} 2 := by
  constructor
  · obtain ⟨μ, h1, h2, h3, h4⟩ := exists_law_two_le_limsup
    have h5 : ∀ x, μ {x} = 0 := fun x => h3 Real.volume_singleton
    exact ⟨μ, h1, h5, h2, le_antisymm h4 (limsup_le_two μ h5 h2)⟩
  · rintro L ⟨μ, h1, h2, h3, rfl⟩
    exact limsup_le_two μ h2 h3

end Shepp
