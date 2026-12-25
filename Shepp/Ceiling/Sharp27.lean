import Shepp.Ceiling.SharpTable
import Shepp.Small.DegreeFive

/-!
# The harmonic ceiling with the constant 27

Up to 6 magnitudes the exact bound is known, up to 64 the increment is compared with `1`, then with the
model with uniform times: a table for `64 ≤ m < 2 ^ 40`, a closed bound beyond.
-/

open MeasureTheory Finset

namespace Shepp

variable {n : ℕ}

theorem bd_all (k : ℕ) (hk : 6 ≤ k) : Bd k (1295 / 100) := by
  have h6 : Bd0 6 0 := fun b hb => by
    have := meanPass_le_half_harmonic_five (le_refl 5) b hb
    norm_num at this ⊢
    linarith
  have hlv : ∀ j < 59, Bd0 (6 + j) (498 / 100) := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := level_all j hj
    have h := Bd0.levels _ 6 (by norm_num) h1 h6
    rw [h2] at h
    have h4 : ((lvSum 6 (Build.levels 6 j) : ℚ) : ℝ) ≤ 498 / 100 := by
      have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
    exact fun b hb => (h b hb).trans (by linarith)
  rcases Nat.lt_or_ge k 65 with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, k = 6 + j := ⟨k - 6, by omega⟩
    exact (hlv j (by omega)).bd.mono (by norm_num)
  have h64 : Bd 64 (498 / 100) := (hlv 58 (by norm_num)).bd
  have hs : (((table.map Row.wt).sum : ℚ) : ℝ) ≤ 789 / 100 := by
    have := (Rat.cast_le (K := ℝ)).2 table_sum; push_cast at this; exact_mod_cast this
  have ht := Bd.table table 64 le_rfl table_chain h64
  rcases Nat.lt_or_ge k (2 ^ 40) with h' | h'
  · exact (ht k (by omega) h'.le).mono (by linarith)
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 ^ 40 + j := ⟨k - 2 ^ 40, by omega⟩
    exact ((ht (2 ^ 40) (by norm_num) le_rfl).end j).mono (by linarith)

/-- **Random kicks, with an explicit constant.** For generic magnitudes in random order with random
signs the mean number of passages is at most `(1/2) (1/2 + … + 1/(n+1)) + 27/4`. -/
theorem meanPass_le_27 (b : Fin (n + 1) → ℝ) (hb : Generic b) :
    meanPass b ≤ (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) / 2 + 27 / 4 := by
  rcases le_or_gt n 5 with h | h
  · linarith [meanPass_le_half_harmonic_five h b hb]
  · have h1 := bd_all (n + 1) (by omega) b hb
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 := Sharp.exceed_le_quarter hb.1
    linarith

/-- **The harmonic ceiling with the constant 27.** For every symmetric law without atoms and every `n`,
`E N_n ≤ 2 (1/2 + 1/3 + … + 1/(n+1)) + 27`. -/
theorem expectedZeros_le_harmonic_add_27 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hatom : ∀ x, μ {x} = 0) (hsymm : μ.map (fun x => -x) = μ) (n : ℕ) :
    expectedZeros μ n ≤ 2 * (∑ s ∈ range (n + 1), 1 / ((s : ℝ) + 1) - 1) + 27 := by
  have : NullSingletonClass μ := ⟨hatom⟩
  have h := expectedZeros_le (n := n) μ hsymm fun b hb => meanPass_le_27 b hb
  linarith

end Shepp

