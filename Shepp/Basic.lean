import Shepp.Defs

/-!
# Objects used in the proof

`signChanges S w` counts the pairs of neighbours in `S` at which `w` has opposite signs.
`suf q u` and `pre q u` are the suffix and prefix minima of `|u|` with value at most `q`.
-/

open MeasureTheory Finset

namespace Shepp

variable {n : ℕ}

/-- The pairs `(i, j)` of neighbouring elements `i < j` of `S`. -/
def nbrs (S : Finset (Fin (n + 1))) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ ∀ m ∈ S, ¬ (p.1 < m ∧ m < p.2)

open Classical in
/-- The number of pairs of neighbours in `S` at which `w` has opposite signs. -/
noncomputable def signChanges (S : Finset (Fin (n + 1))) (w : Fin (n + 1) → ℝ) : ℕ :=
  #((nbrs S).filter fun p => w p.1 * w p.2 < 0)

/-- `w` with the signs of the odd-indexed entries reversed. -/
def alt (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := fun l => (-1) ^ (l : ℕ) * w l

open Classical in
/-- Suffix minima of `|u|`, restricted to values at most `q`. -/
noncomputable def suf (q : ℝ) (u : Fin (n + 1) → ℝ) : Finset (Fin (n + 1)) :=
  univ.filter fun j => |u j| ≤ q ∧ ∀ l, j < l → |u j| < |u l|

open Classical in
/-- Prefix minima of `|u|`, restricted to values at most `q`. -/
noncomputable def pre (q : ℝ) (u : Fin (n + 1) → ℝ) : Finset (Fin (n + 1)) :=
  univ.filter fun j => |u j| ≤ q ∧ ∀ l, l < j → |u j| < |u l|

end Shepp
