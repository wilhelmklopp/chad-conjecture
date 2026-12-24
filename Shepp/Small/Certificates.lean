import Shepp.Small.Fast

/-!
# The certificates for up to five magnitudes

The trees were found by a search outside Lean. Nothing about them is trusted: `check` and, for five
magnitudes, the faster `Fast.go` are evaluated by Lean's kernel, and `weight_le_of_check` and
`Fast.weight_le_of_go` prove that a successful check implies the bound.
-/

namespace Shepp.Small

theorem orders_one : OrdersComplete 1 := by unfold OrdersComplete; decide +kernel

theorem orders_two : OrdersComplete 2 := by unfold OrdersComplete; decide +kernel

theorem orders_three : OrdersComplete 3 := by unfold OrdersComplete; decide +kernel

theorem orders_four : OrdersComplete 4 := by unfold OrdersComplete; decide +kernel

def tree3 : Tree :=
  .node 0 2 1 1 .leaf .leaf

def tree4 : Tree :=
  .node 1 3 1 1 (.node 0 3 1 2 (.node 0 2 1 1 .leaf .leaf) (.node 0 2 1 2 (.node 2 3 2 1 .leaf
  (.node 1 2 1 1 .leaf .leaf)) (.node 0 3 1 1 .leaf (.node 0 2 1 1 .leaf .leaf)))) (.node 0 2 1 2
  (.node 2 3 1 1 .leaf .leaf) (.node 2 3 1 2 .leaf .leaf))

def tree5 : Tree :=
  .node 0 4 1 1 (.node 2 4 1 1 (.node 1 4 1 2 (.node 0 4 1 2 (.node 1 3 1 1 (.node 0 3 1 2 .leaf
  .leaf) .leaf) (.node 0 3 1 1 (.node 1 3 1 1 (.node 3 4 2 1 (.node 0 4 1 1 .leaf .leaf) (.node 0
  3 1 1 (.node 0 3 1 2 (.node 2 3 1 1 (.node 1 3 1 1 (.node 3 4 3 1 .leaf (.node 1 3 1 2 (.node 2
  3 1 1 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)) (.node 0 1 1 1 .leaf .leaf)) (.node 0 1
  1 1 (.node 1 3 1 1 .leaf .leaf) (.node 0 2 1 1 .leaf .leaf)))) (.node 1 3 1 1 (.node 0 3 1 1
  (.node 3 4 1 1 (.node 0 4 1 1 (.node 1 4 1 1 .leaf (.node 1 3 1 1 .leaf .leaf)) (.node 1 3 1 1
  .leaf .leaf)) (.node 0 3 1 1 (.node 1 3 1 2 (.node 2 3 1 1 (.node 3 4 2 1 (.node 0 4 1 1 .leaf
  .leaf) (.node 0 3 1 2 (.node 2 3 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf) (.node 3 4 1 1 .leaf
  .leaf))) (.node 0 4 1 1 .leaf .leaf)) (.node 1 4 1 1 (.node 0 4 1 1 .leaf .leaf) (.node 2 3 1 1
  .leaf .leaf))) (.node 1 4 1 1 .leaf .leaf))) (.node 0 1 1 1 (.node 3 4 1 1 (.node 1 4 1 1
  (.node 0 4 1 1 .leaf .leaf) .leaf) (.node 1 3 1 1 .leaf .leaf)) (.node 0 2 1 1 (.node 3 4 1 1
  (.node 2 4 1 1 .leaf .leaf) .leaf) (.node 0 4 1 1 (.node 3 4 1 1 .leaf .leaf) (.node 3 4 1 1
  .leaf .leaf))))) (.node 1 4 1 1 (.node 0 3 1 1 (.node 3 4 1 1 (.node 2 4 1 1 .leaf .leaf)
  .leaf) (.node 0 2 1 1 (.node 2 3 1 1 .leaf .leaf) (.node 0 4 1 1 .leaf .leaf))) (.node 0 1 1 1
  (.node 1 2 1 1 (.node 0 2 1 1 .leaf .leaf) (.node 0 3 1 2 .leaf (.node 0 2 2 1 .leaf (.node 0 1
  1 1 .leaf .leaf)))) (.node 0 3 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 0 2 1 1 (.node 1 2 1 1
  .leaf .leaf) .leaf)))))) (.node 0 2 1 2 (.node 1 3 1 1 (.node 0 3 1 2 (.node 3 4 1 1 .leaf
  (.node 1 3 1 2 (.node 3 4 1 1 .leaf (.node 0 3 1 3 .leaf .leaf)) (.node 3 4 1 1 .leaf .leaf)))
  .leaf) (.node 1 4 1 1 .leaf (.node 0 1 1 1 (.node 1 3 1 1 .leaf .leaf) .leaf))) (.node 1 3 1 1
  (.node 0 3 1 1 (.node 2 3 1 1 (.node 0 3 1 1 (.node 2 3 1 1 (.node 2 3 1 1 (.node 2 3 1 1
  (.node 3 4 1 1 (.node 1 4 1 1 .leaf (.node 0 1 1 1 .leaf .leaf)) (.node 1 3 1 2 (.node 0 3 1 2
  (.node 3 4 1 1 .leaf (.node 2 3 1 1 .leaf .leaf)) (.node 0 4 1 2 .leaf .leaf)) (.node 1 4 1 1
  (.node 0 1 1 1 .leaf .leaf) (.node 0 1 1 1 .leaf .leaf)))) (.node 1 4 1 1 .leaf .leaf)) (.node
  1 4 1 1 .leaf .leaf)) (.node 1 4 1 1 .leaf .leaf)) (.node 1 4 1 1 .leaf .leaf)) (.node 0 1 1 1
  .leaf .leaf)) (.node 0 1 1 1 (.node 1 4 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf) (.node 0 4 1 1
  (.node 2 4 1 1 .leaf .leaf) (.node 0 2 1 1 .leaf .leaf)))) (.node 0 3 1 2 (.node 1 4 1 1 .leaf
  (.node 1 2 2 1 .leaf (.node 0 1 1 2 (.node 1 3 1 1 .leaf (.node 0 2 1 1 .leaf .leaf)) .leaf)))
  (.node 0 1 1 1 (.node 1 4 1 1 (.node 0 4 1 1 .leaf .leaf) (.node 1 2 1 1 .leaf (.node 1 3 1 1
  .leaf (.node 0 1 1 1 (.node 0 2 1 1 .leaf (.node 0 4 2 1 .leaf (.node 0 3 1 1 .leaf .leaf)))
  .leaf)))) (.node 0 2 1 1 (.node 1 4 1 1 .leaf .leaf) (.node 0 4 1 1 (.node 1 4 1 1 (.node 0 3 1
  1 .leaf .leaf) .leaf) (.node 0 3 1 1 .leaf .leaf)))))))) (.node 0 2 1 1 (.node 2 4 2 1 (.node 3
  4 1 1 (.node 1 3 1 1 (.node 0 4 2 1 (.node 2 4 1 1 (.node 0 4 1 1 .leaf .leaf) .leaf) .leaf)
  (.node 1 4 1 1 (.node 0 4 1 1 (.node 2 4 1 1 .leaf .leaf) .leaf) (.node 1 3 1 2 .leaf (.node 1
  2 1 1 (.node 1 4 1 1 .leaf .leaf) (.node 1 3 1 1 .leaf (.node 1 2 1 1 .leaf (.node 1 4 1 1
  (.node 0 4 1 1 .leaf .leaf) (.node 0 4 2 1 (.node 2 4 1 1 (.node 0 4 1 1 .leaf .leaf) .leaf)
  (.node 2 3 1 1 .leaf .leaf))))))))) (.node 1 3 1 1 (.node 0 3 1 1 (.node 3 4 1 1 .leaf (.node 2
  3 1 1 (.node 0 3 1 2 (.node 3 4 1 1 (.node 1 3 1 1 .leaf .leaf) (.node 1 3 1 2 (.node 2 3 1 3
  (.node 3 4 1 1 .leaf (.node 0 3 1 2 (.node 2 3 1 1 .leaf .leaf) .leaf)) .leaf) (.node 2 4 1 1
  .leaf .leaf))) .leaf) .leaf)) (.node 0 1 1 1 .leaf .leaf)) (.node 1 4 3 2 (.node 0 4 2 1 (.node
  3 4 1 1 .leaf .leaf) .leaf) (.node 1 2 1 1 .leaf (.node 0 3 1 1 (.node 1 2 1 1 .leaf (.node 1 3
  1 1 .leaf .leaf)) (.node 0 4 3 1 .leaf (.node 1 4 1 1 .leaf .leaf))))))) (.node 1 3 1 1 (.node
  0 3 1 1 (.node 3 4 3 1 .leaf (.node 1 3 1 2 (.node 0 3 1 4 (.node 3 4 2 1 .leaf .leaf) .leaf)
  .leaf)) .leaf) (.node 0 3 1 1 (.node 3 4 3 1 .leaf .leaf) .leaf))) (.node 0 3 2 1 (.node 3 4 1
  1 (.node 1 4 1 2 (.node 2 4 1 1 .leaf (.node 2 3 1 1 .leaf .leaf)) (.node 1 3 1 1 (.node 2 4 1
  1 .leaf .leaf) (.node 0 1 1 1 (.node 1 4 1 1 .leaf (.node 1 3 1 1 .leaf (.node 2 4 2 1 .leaf
  .leaf))) (.node 0 4 1 1 .leaf .leaf)))) (.node 1 3 1 1 (.node 2 3 1 1 (.node 0 3 1 3 (.node 3 4
  1 1 .leaf (.node 2 3 1 2 (.node 3 4 1 1 (.node 1 3 1 1 .leaf .leaf) (.node 1 3 1 2 (.node 3 4 1
  1 .leaf (.node 2 3 1 2 .leaf .leaf)) (.node 1 4 1 1 .leaf .leaf))) .leaf)) .leaf) (.node 1 2 1
  1 .leaf .leaf)) (.node 1 4 3 2 (.node 2 3 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf) (.node 0 1 1 1
  (.node 2 3 1 1 (.node 1 3 1 1 .leaf .leaf) .leaf) (.node 2 3 1 1 .leaf .leaf))))) (.node 1 4 1
  1 (.node 2 4 1 1 .leaf .leaf) (.node 1 3 1 1 .leaf (.node 2 4 1 1 .leaf .leaf)))))

def tree2 : Tree := .node 0 1 1 1 .leaf .leaf

theorem check_two : check 1 tree2 (items 1) = true := by decide +kernel

theorem check_three : check 4 tree3 (items 2) = true := by decide +kernel

theorem check_four : check 24 tree4 (items 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_five : Fast.go 15 (items 4).length (Fast.pkL 16 ((items 4).map Prod.fst)) 192 tree5
    ((List.range 5).map fun c => (Fast.pkL 16 (Fast.digs 25 (items 4) c), 25)) = true := by
  decide +kernel

theorem shape_five : Fast.Shape 5 25 (items 4) := by unfold Fast.Shape; decide +kernel

theorem weight_five (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) : weight x (items 4) ≤ (192 : ℕ) :=
  Fast.weight_le_of_go (v := 15) (w := 16) (o := 25) rfl shape_five (by norm_num)
    (by decide +kernel) (by decide +kernel) tree5 (by decide +kernel) check_five hx

end Shepp.Small
