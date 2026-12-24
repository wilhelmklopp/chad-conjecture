import Shepp.Ceiling.Increment
import Shepp.Ceiling.Reduction

/-!
# Random signs: the numbers that have to be counted

For coefficients `±1` all magnitudes are equal. After a small change of the magnitudes the increment `Fd` for
`k = m + 1` kicks is at most `U m = (m + 1) * cnt m / 2 ^ m`. Here `cnt m` counts sign vectors of length
`m` with sum `0` and first moment `0` (`m` even), or with sum `1` and first moment at most `m + 1` in absolute
value (`m` odd). The moment is taken about the centre and doubled, so it is an integer.
-/

open Finset

namespace Shepp.Signs

/-- A sign as an integer. -/
def sz (e : Bool) : ℤ := if e then 1 else -1

/-- Sum of the signs. -/
def tot {m : ℕ} (e : Fin m → Bool) : ℤ := ∑ j, sz (e j)

/-- Twice the first moment of the signs about the centre: the places have the weights `1 - m, 3 - m, …, m - 1`. -/
def mom {m : ℕ} (e : Fin m → Bool) : ℤ := ∑ j : Fin m, (2 * ((j : ℕ) : ℤ) + 1 - m) * sz (e j)

/-- Even length: sum `0` and moment `0`. -/
def cntZero (m : ℕ) : ℕ := #{e : Fin m → Bool | tot e = 0 ∧ mom e = 0}

/-- Odd length: sum `1` and moment at most `m + 1`. -/
def cntOne (m : ℕ) : ℕ := #{e : Fin m → Bool | tot e = 1 ∧ |mom e| ≤ m + 1}

/-- The bound for the increment with `m + 1` nearly equal magnitudes. -/
noncomputable def U (m : ℕ) : ℝ := (m + 1) * (if Even m then cntZero m else cntOne m) / 2 ^ m

end Shepp.Signs
