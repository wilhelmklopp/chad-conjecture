import Shepp.Law

/-! # One symmetric law with `limsup E N_n / log n ≥ 2` -/

open MeasureTheory ProbabilityTheory Filter

namespace Shepp

/-- **Theorem S.** There is one probability law on the reals, symmetric and with a density, such
that for every `c < 2` the expected number of distinct real zeros of a random polynomial of degree
`n` with independent coefficients of this law is at least `c * log n` for infinitely many `n`. -/
theorem exists_law_frequently_ge :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.map (fun x => -x) = μ ∧ μ ≪ volume ∧
      ∀ c < 2, ∃ᶠ n : ℕ in atTop, c * Real.log n ≤ expectedZeros μ n :=
  ⟨law, inferInstance, law_symmetric, law_absolutelyContinuous, fun _ hc => frequently_law hc⟩

/-- Theorem S written with a limsup. -/
theorem exists_law_two_le_limsup :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.map (fun x => -x) = μ ∧ μ ≪ volume ∧
      2 ≤ limsup (fun n : ℕ => ((expectedZeros μ n / Real.log n : ℝ) : EReal)) atTop := by
  obtain ⟨μ, h1, h2, h3, h4⟩ := exists_law_frequently_ge
  refine ⟨μ, h1, h2, h3, EReal.ge_of_forall_gt_iff_ge.1 fun c hc => ?_⟩
  have hc2 : c < 2 := EReal.coe_lt_coe_iff.1 (show (c : EReal) < ((2 : ℝ) : EReal) from hc)
  refine le_limsup_of_frequently_le
    (((h4 c hc2).and_eventually (eventually_ge_atTop 2)).mono fun n hn => ?_)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn.2)
  exact EReal.coe_le_coe_iff.2 ((le_div_iff₀ hlog).2 hn.1)

/-- The conjecture of L. Shepp (Moscow Math. J. 10 (2010), no. 4, p. 809), "the expected number of
real zeros for an arbitrary distribution `F` is asymptotically at most `c log n`, with `c = 1`", is
false, even for symmetric laws with a density. -/
theorem not_shepp_conjecture :
    ¬ ∀ μ : Measure ℝ, IsProbabilityMeasure μ → μ.map (fun x => -x) = μ → μ ≪ volume →
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, expectedZeros μ n ≤ (1 + ε) * Real.log n := by
  intro h
  obtain ⟨μ, h1, h2, h3, h4⟩ := exists_law_frequently_ge
  have h5 := h μ h1 h2 h3 (1 / 4) (by norm_num)
  obtain ⟨n, hn, hle, hn2⟩ :=
    ((h4 (3 / 2) (by norm_num)).and_eventually (h5.and (eventually_ge_atTop 2))).exists
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  linarith

/-- The number of distinct real zeros is integrable, so the integral in `expectedZeros` is a true
expectation and not the default value `0`. -/
theorem integrable_ncard_realZeros (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    Integrable (fun a : Fin (n + 1) → ℝ => ((realZeros a).ncard : ℝ)) (Measure.pi fun _ => μ) := by
  refine Integrable.of_bound ((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp
    measurable_ncard_realZeros).aestronglyMeasurable (n : ℝ) (ae_of_all _ fun a => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast ncard_realZeros_le _

/-- `expectedZeros μ n` is the expected number of distinct real zeros of
`X 0 + X 1 * x + … + X n * x ^ n` for any independent random variables `X 0, X 1, …` with law `μ`,
on any probability space. -/
theorem expectedZeros_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ l, Measurable (X l)) (hind : iIndepFun X P) (hlaw : ∀ l, P.map (X l) = μ) (n : ℕ) :
    expectedZeros μ n
      = ∫ ω, ((realZeros fun l : Fin (n + 1) => X l ω).ncard : ℝ) ∂P := by
  have h1 : iIndepFun (fun l : Fin (n + 1) => X l) P := hind.precomp Fin.val_injective
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (f := fun l : Fin (n + 1) => X l)
    fun l => (hX l).aemeasurable).1 h1
  simp only [hlaw] at h2
  have hm : Measurable fun ω => fun l : Fin (n + 1) => X l ω := Measurable.of_eval fun l => hX l
  rw [expectedZeros, ← h2, integral_map hm.aemeasurable]
  exact ((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp
    measurable_ncard_realZeros).aestronglyMeasurable

end Shepp
