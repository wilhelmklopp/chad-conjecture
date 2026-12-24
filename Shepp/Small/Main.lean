import Shepp.Ceiling.Main
import Shepp.Small.Certificates

/-!
# The exact bound in small degrees

`E N_n ≤ 2 (1/2 + 1/3 + … + 1/(n+1))`, without an additive constant, for `n ≤ 4` and every symmetric
law without atoms.
-/

open MeasureTheory Finset

namespace Shepp

namespace Small

theorem meanPass_comp_perm {N : ℕ} (b : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    meanPass (b ∘ σ) = meanPass b := by
  unfold meanPass avgPerm
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => rfl

theorem generic_comp_perm {N : ℕ} {b : Fin N → ℝ} (hb : Generic b) (σ : Equiv.Perm (Fin N)) :
    Generic (b ∘ σ) := by
  refine ⟨fun j => hb.1 _, fun c hc h => hb.2 (c ∘ σ.symm) ?_ ?_⟩
  · intro h0
    apply hc
    funext j
    have := congrFun h0 (σ j)
    simpa using this
  · rw [← h, ← Equiv.sum_comp σ]
    simp

/-- If all increments up to `m + 1` ordered magnitudes are at most one, the mean number of passages
is at most half the harmonic sum. -/
theorem meanPass_le_of_Fd_le {M : ℕ} (hF : ∀ m, 1 ≤ m → m ≤ M → ∀ b : Fin (m + 1) → ℝ,
    (∀ j, 0 < b j) → Monotone b → Fd b ≤ 1) (m : ℕ) (hm : m ≤ M) :
    ∀ b : Fin (m + 1) → ℝ, Generic b → Monotone b →
      2 * meanPass b ≤ ∑ s ∈ range (m + 1), 1 / ((s : ℝ) + 1) - 1 := by
  induction m with
  | zero => intro b _ _; rw [meanPass_one]; simp
  | succ m ih =>
    intro b hb hmono
    have h1 := meanPass_succ (by omega : 1 ≤ m + 1) b hb
    have h2 := hF (m + 1) (by omega) hm b hb.1 hmono
    have h3 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 2)))) =>
      ih (by omega) (others b i) (generic_others hb i)
        (hmono.comp (Fin.strictMono_succAbove i).monotone)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h3
    push_cast at h1 h3
    rw [sum_range_succ]
    set H := ∑ s ∈ range (m + 1), 1 / ((s : ℝ) + 1)
    have hk : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    push_cast
    refine le_of_mul_le_mul_right ?_ hk
    have e1 : 2 * meanPass b * ((m : ℝ) + 1 + 1) = 2 * ∑ i, meanPass (others b i) + Fd b := by
      rw [h1]; field_simp
    have e2 : (H + 1 / ((m : ℝ) + 1 + 1) - 1) * ((m : ℝ) + 1 + 1)
        = ((m : ℝ) + 1 + 1) * (H - 1) + 1 := by field_simp; ring
    rw [e1, e2]
    linarith

theorem Fd_le_one {m : ℕ} (h1 : 1 ≤ m) (h4 : m ≤ 4) {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j)
    (hmono : Monotone b) : Fd b ≤ 1 := by
  interval_cases m
  · exact Fd_le_one_of_check orders_one (bound := 1) (by decide) tree2 (by decide +kernel)
      check_two hb hmono
  · exact Fd_le_one_of_check orders_two (bound := 4) (by decide) tree3 (by decide +kernel)
      check_three hb hmono
  · exact Fd_le_one_of_check orders_three (bound := 24) (by decide) tree4 (by decide +kernel)
      check_four hb hmono
  · exact Fd_le_one_of_weight orders_four (bound := 192) (by decide) weight_five hb hmono

end Small

open Shepp.Small

/-- **Random kicks, up to five.** For at most five generic magnitudes in random order with random
signs the mean number of passages is at most `(1/2) (1/2 + 1/3 + … + 1/N)`. -/
theorem meanPass_le_half_harmonic {n : ℕ} (hn : n ≤ 4) (b : Fin (n + 1) → ℝ) (hb : Generic b) :
    meanPass b ≤ (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) / 2 := by
  have h := meanPass_le_of_Fd_le (M := 4) (fun m h1 h4 b hb hmono => Fd_le_one h1 h4 hb hmono)
    n hn (b ∘ Tuple.sort b) (generic_comp_perm hb _) (Tuple.monotone_sort b)
  rw [meanPass_comp_perm] at h
  linarith

/-- **The exact bound for `n ≤ 4`.** For every symmetric law without atoms the expected number of
distinct real zeros of a random polynomial of degree `n ≤ 4` with independent coefficients of this
law is at most `2 (1/2 + 1/3 + … + 1/(n+1))`. -/
theorem expectedZeros_le_two_harmonic {n : ℕ} (hn : n ≤ 4) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hatom : ∀ x, μ {x} = 0) (hsymm : μ.map (fun x => -x) = μ) :
    expectedZeros μ n ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) := by
  have : NullSingletonClass μ := ⟨hatom⟩
  have h := expectedZeros_le μ hsymm fun b hb => meanPass_le_half_harmonic hn b hb
  linarith

/-- Degree two: a random quadratic has on average at most `5/3` real zeros. -/
theorem expectedZeros_two_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0)
    (hsymm : μ.map (fun x => -x) = μ) : expectedZeros μ 2 ≤ 5 / 3 := by
  refine (expectedZeros_le_two_harmonic (by norm_num) μ hatom hsymm).trans (le_of_eq ?_)
  norm_num [sum_range_succ]

/-- Degree three: at most `13/6`. -/
theorem expectedZeros_three_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0)
    (hsymm : μ.map (fun x => -x) = μ) : expectedZeros μ 3 ≤ 13 / 6 := by
  refine (expectedZeros_le_two_harmonic (by norm_num) μ hatom hsymm).trans (le_of_eq ?_)
  norm_num [sum_range_succ]

/-- Degree four: at most `77/30`. -/
theorem expectedZeros_four_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hatom : ∀ x, μ {x} = 0)
    (hsymm : μ.map (fun x => -x) = μ) : expectedZeros μ 4 ≤ 77 / 30 := by
  refine (expectedZeros_le_two_harmonic (by norm_num) μ hatom hsymm).trans (le_of_eq ?_)
  norm_num [sum_range_succ]

end Shepp
