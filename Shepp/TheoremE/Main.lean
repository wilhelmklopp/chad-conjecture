import Shepp.TheoremE.Gaps
import Shepp.TheoremE.Degrees

/-!
# Theorem E: along the degrees `low k` the law of Theorem 1 has few real zeros

At the degree `low k` the block `k + 1` is present with few places, and these places alone decide the
hull. So the mean number of real zeros is `O(log log)`, and the lower limit of
`E N_n / log n` is `0`.
-/

open MeasureTheory Finset Filter Topology

namespace Shepp.Lower

theorem log_abs_coeffFun {x : ℝ} (hx : x ≠ 0) :
    Real.log |coeffFun x| = height (block x) - Real.exp (slope (block x) * |x|) := by
  rw [coeffFun, abs_piece _ _ hx, Real.log_exp]

/-- **G7.** -/
theorem ncard_le_of_good (k : ℕ) (hk : 1 ≤ k) {u : Fin (low k + 1) → ℝ}
    (hu : u ∈ good (low k) (cut (k + 2)) (1 / (low k : ℝ) ^ 4)) (hJ : ∃ l, |u l| ≤ cut (k + 1)) :
    (realZeros (coeffFun ∘ u)).ncard
      ≤ 2 * (#(suf (cut (k + 1)) u) + #(pre (cut (k + 1)) u)) + 2 := by
  obtain ⟨h256, -, hdeg, -⟩ := low_le k hk
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hm : (256 : ℝ) ≤ low k := by exact_mod_cast h256
  have hdeg' : (low k : ℝ) ≤ deg (k + 1) := by exact_mod_cast hdeg
  have hu0 : ∀ l, u l ≠ 0 := fun l => abs_pos.1 ((cut_pos _).trans (hu1 l))
  have hsl : ((low k : ℝ) + 2) * (low k : ℝ) ^ 4 ≤ slope (k + 1) := by
    unfold slope
    calc _ ≤ ((low k : ℝ) + 2) * ((low k : ℝ) + 2) ^ 4 := by gcongr; linarith
      _ = ((low k : ℝ) + 2) ^ 5 := by ring
      _ ≤ _ := by gcongr
  have hblock : ∀ l, |u l| ≤ cut (k + 1) → block (u l) = k + 1 := fun l hl =>
    block_eq (hu1 l) (Or.inr hl)
  have hδ : (0 : ℝ) < 1 / (low k : ℝ) ^ 4 := by positivity
  have hinj : ∀ i l, i ≠ l → |u i| ≠ |u l| := by
    intro i l hil h
    have := hu2 i l hil
    rw [h, sub_self, abs_zero] at this
    linarith
  have hgap := gap_two_levels (c := fun l => Real.log |(coeffFun ∘ u) l|) (u := u)
    (q := cut (k + 1)) (h := height (k + 1)) (B := Real.exp (slope (k + 1)))
    (D := fun l => Real.exp (slope (k + 1) * |u l|)) h256 ?_ hJ ?_ ?_ ?_ hinj ?_
  · have h1 := ncard_le_of_gap (a := coeffFun ∘ u)
      (fun l => piece_ne_zero _ _ (hu0 l)) (by simp) (by simp) hgap
    have h2 := card_nbrs_add_one_le (S := insert 0 (insert (Fin.last (low k))
      (suf (cut (k + 1)) u ∪ pre (cut (k + 1)) u))) ⟨0, by simp⟩
    have h3 := card_insert_le 0 (insert (Fin.last (low k))
      (suf (cut (k + 1)) u ∪ pre (cut (k + 1)) u))
    have h4 := card_insert_le (Fin.last (low k)) (suf (cut (k + 1)) u ∪ pre (cut (k + 1)) u)
    have h5 := card_union_le (suf (cut (k + 1)) u) (pre (cut (k + 1)) u)
    omega
  · have h1 := Real.add_one_le_exp (slope (k + 1))
    have h2 : (1 : ℝ) ≤ (low k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  · intro l hl
    simp only [Function.comp]
    rw [log_abs_coeffFun (hu0 l), hblock l hl]
  · intro l _
    have hs := (slope_pos (k + 1)).le
    refine ⟨Real.one_le_exp (mul_nonneg hs (abs_nonneg _)), Real.exp_le_exp.2 ?_⟩
    calc _ ≤ slope (k + 1) * 1 := mul_le_mul_of_nonneg_left (hu3 l) hs
      _ = _ := mul_one _
  · intro i l _ _ hil
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := hu2 i l (fun e => by rw [e] at hil; exact lt_irrefl _ hil)
    rw [abs_of_neg (by linarith)] at h1
    have h2 : (low k : ℝ) + 2 ≤ slope (k + 1) * (1 / (low k : ℝ) ^ 4) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      exact hsl
    have h3 : slope (k + 1) * (1 / (low k : ℝ) ^ 4) ≤ slope (k + 1) * (|u l| - |u i|) :=
      mul_le_mul_of_nonneg_left (by linarith) (slope_pos _).le
    linarith
  · intro l hl
    simp only [Function.comp]
    rw [log_abs_coeffFun (hu0 l)]
    have hb : block (u l) ≤ k := by
      by_contra hcon
      rcases (block_spec (hu0 l)).2 with h | h
      · omega
      · exact absurd (h.trans (cut_strictAnti.antitone (by omega : k + 1 ≤ block (u l))))
          (not_le.2 hl)
    have h1 : 0 ≤ height (block (u l)) := height_mono (Nat.zero_le _)
    have h2 := height_mono hb
    have h3 := height_le k
    have h4 := Real.exp_pos (slope (block (u l)) * |u l|)
    have h5 : Real.exp (slope (block (u l)) * |u l|) ≤ Real.exp (slope (k + 1)) := by
      refine Real.exp_le_exp.2 ?_
      calc _ ≤ slope (block (u l)) * 1 := mul_le_mul_of_nonneg_left (hu3 l) (slope_pos _).le
        _ = slope (block (u l)) := mul_one _
        _ ≤ _ := slope_mono (by omega)
    have h6 : height (k + 1)
        = height k + ((deg (k + 1) : ℝ) + 2) ^ 2 * Real.exp (slope (k + 1)) := rfl
    have h7 : ((low k : ℝ) + 2) ^ 2 * Real.exp (slope (k + 1))
        ≤ ((deg (k + 1) : ℝ) + 2) ^ 2 * Real.exp (slope (k + 1)) := by gcongr
    refine ⟨by linarith, by linarith, by linarith⟩

/-- **G10.** The mean number of real zeros at the degree `low k`. -/
theorem expectedZeros_low_le (k : ℕ) (hk : 1 ≤ k) :
    expectedZeros law (low k) ≤ 19 + 8 * Real.log (2 + 4 * ((k + 1) * expo k : ℕ)) := by
  obtain ⟨-, -, -, hmq⟩ := low_le k hk
  have hq0 := (cut_pos (k + 1)).le
  have hq1 := cut_le_one (k + 1)
  obtain ⟨i1, e1⟩ := integral_card_suf_le (m := low k) hq0 hq1
  obtain ⟨i2, e2⟩ := integral_card_pre_le (m := low k) hq0 hq1
  have hbad := prob_bad k hk
  have hev := (measurableSet_ev k).compl
  set P := Measure.pi fun _ : Fin (low k + 1) => unif with hP
  have i3 : Integrable ((ev k)ᶜ.indicator fun _ => (low k : ℝ)) P :=
    (integrable_const _).indicator hev
  have hle : ∀ u : Fin (low k + 1) → ℝ, ((realZeros (coeffFun ∘ u)).ncard : ℝ)
      ≤ (ev k)ᶜ.indicator (fun _ => (low k : ℝ)) u
        + (2 * ((#(suf (cut (k + 1)) u) : ℝ) + (#(pre (cut (k + 1)) u) : ℝ)) + 2) := by
    intro u
    by_cases hu : u ∈ ev k
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hu), zero_add]
      exact_mod_cast ncard_le_of_good k hk hu.1 hu.2
    · rw [Set.indicator_of_mem (Set.mem_compl hu)]
      have h1 : ((realZeros (coeffFun ∘ u)).ncard : ℝ) ≤ low k := by
        exact_mod_cast ncard_realZeros_le _
      have h2 : (0 : ℝ) ≤ 2 * ((#(suf (cut (k + 1)) u) : ℝ) + (#(pre (cut (k + 1)) u) : ℝ)) + 2 := by
        positivity
      linarith
  have i12 : Integrable (fun u => (#(suf (cut (k + 1)) u) : ℝ) + (#(pre (cut (k + 1)) u) : ℝ)) P :=
    i1.add i2
  have i4 : Integrable (fun u => 2 * ((#(suf (cut (k + 1)) u) : ℝ)
      + (#(pre (cut (k + 1)) u) : ℝ)) + 2) P := (i12.const_mul 2).add (integrable_const 2)
  have h1 : expectedZeros law (low k) ≤ ∫ u, ((ev k)ᶜ.indicator (fun _ => (low k : ℝ)) u
        + (2 * ((#(suf (cut (k + 1)) u) : ℝ) + (#(pre (cut (k + 1)) u) : ℝ)) + 2)) ∂P := by
    rw [law, expectedZeros_map measurable_coeffFun]
    exact integral_mono (integrable_ncard measurable_coeffFun) (i3.add i4) hle
  rw [integral_add i3 i4, integral_add (i12.const_mul 2) (integrable_const 2),
    integral_const_mul, integral_add i1 i2, integral_indicator hev, setIntegral_const,
    integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul] at h1
  have h2 : Real.log (1 + ((low k : ℝ) + 1) * cut (k + 1))
      ≤ Real.log (2 + 4 * ((k + 1) * expo k : ℕ)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [← hmq]
    linarith
  linarith

theorem le_low (k : ℕ) : k ≤ (k + 1) * expo k := by
  nlinarith [le_expo k]

/-- Along the degrees `low k` the quotient is eventually below every positive number. -/
theorem eventually_low_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, expectedZeros law (low k) / Real.log (low k) ≤ ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δ := ε * Real.log 2 / 64 with hδ
  have hδ0 : 0 < δ := by positivity
  have hL : Tendsto (fun k : ℕ => (((k + 1) * expo k : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun k _ => by
      show (k : ℝ) ≤ (((k + 1) * expo k : ℕ) : ℝ); exact_mod_cast le_low k) tendsto_natCast_atTop_atTop
  have hL2 : Tendsto (fun k : ℕ => 2 + 4 * (((k + 1) * expo k : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (hL.const_mul_atTop (by norm_num))
  have h1 := hL2.eventually (Real.isLittleO_log_id_atTop.bound hδ0)
  filter_upwards [h1, hL.eventually_ge_atTop ((19 + 16 * δ) / (32 * δ)), eventually_ge_atTop 1]
    with k hk1 hk2 hk
  have hE := expectedZeros_low_le k hk
  obtain ⟨-, hdl, -, -⟩ := low_le k hk
  have hLpos : (1 : ℝ) ≤ (((k + 1) * expo k : ℕ) : ℝ) := by
    exact_mod_cast hk.trans (le_low k)
  have hlog : (((k + 1) * expo k : ℕ) : ℝ) * Real.log 2 ≤ Real.log (low k) := by
    have e : (((k + 1) * expo k : ℕ) : ℝ) * Real.log 2 = Real.log (deg k) := by
      rw [log_deg]; push_cast; ring
    rw [e]
    exact Real.log_le_log (by exact_mod_cast one_le_deg k) (by exact_mod_cast hdl)
  generalize (((k + 1) * expo k : ℕ) : ℝ) = L at *
  rw [id, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 2 + 4 * L)] at hk1
  have hk1' := (le_abs_self _).trans hk1
  rw [div_le_iff₀ (by positivity)] at hk2
  have hpos : 0 < L * Real.log 2 := by positivity
  rw [div_le_iff₀ (hpos.trans_le hlog)]
  have h2 : ε * (L * Real.log 2) = 64 * (L * δ) := by rw [hδ]; ring
  have h3 := mul_le_mul_of_nonneg_left hlog hε.le
  linarith

theorem tendsto_low : Tendsto low atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun k hk => (low_le k hk).2.1) tendsto_deg

/-- For every `ε > 0`, `E N_n ≤ ε log n` for infinitely many `n`. -/
theorem frequently_law_le {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, expectedZeros law n / Real.log n ≤ ε :=
  tendsto_low.frequently (eventually_low_le hε).frequently

/-- **Theorem E** of the supplement. `law` is the law of Theorem 1. -/
theorem liminf_law_eq_zero :
    liminf (fun n : ℕ => ((expectedZeros law n / Real.log n : ℝ) : EReal)) atTop = 0 := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_) ?_
  · have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
    exact liminf_le_of_frequently_le' ((frequently_law_le hz0).mono fun n hn =>
      EReal.coe_le_coe_iff.2 hn)
  · refine le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
    have h : 0 ≤ expectedZeros law n / Real.log n :=
      div_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
    exact_mod_cast h

/-- One symmetric law with a density has the lower limit `0` and the upper limit at least `2`. So
`E N_n / log n` does not converge for it. -/
theorem exists_law_liminf_eq_zero_two_le_limsup :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.map (fun x => -x) = μ ∧ μ ≪ volume ∧
      liminf (fun n : ℕ => ((expectedZeros μ n / Real.log n : ℝ) : EReal)) atTop = 0 ∧
      2 ≤ limsup (fun n : ℕ => ((expectedZeros μ n / Real.log n : ℝ) : EReal)) atTop := by
  refine ⟨law, inferInstance, law_symmetric, law_absolutelyContinuous, liminf_law_eq_zero,
    EReal.ge_of_forall_gt_iff_ge.1 fun c hc => ?_⟩
  have hc2 : c < 2 := EReal.coe_lt_coe_iff.1 (show (c : EReal) < ((2 : ℝ) : EReal) from hc)
  refine le_limsup_of_frequently_le
    (((frequently_law hc2).and_eventually (eventually_ge_atTop 2)).mono fun n hn => ?_)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn.2)
  exact EReal.coe_le_coe_iff.2 ((le_div_iff₀ hlog).2 hn.1)

end Shepp.Lower
