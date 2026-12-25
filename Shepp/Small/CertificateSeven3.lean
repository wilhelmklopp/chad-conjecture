import Shepp.Small.CertificateSevenRoot

/-!
# The certificate for seven magnitudes, part 3 of 3

The tree has 3801 leaves. It is cut into 34 parts, which are checked one by one, because the kernel keeps
all numbers of a theorem in memory until it is done with it. `part7_n` is the `n`-th part, and `go7_n` says
that it passes the check at its place in the tree. The trees were found by a search outside Lean.
-/

namespace Shepp.Small.Fast

def part7_24 : Tree :=
  .node 5 0 1 1 (.node 2 4 1 1 (.node 0 3 1 1 (.node 3 4 1 1 .leaf (.node 5 3 3 5 (.node 6 3 1 1
  .leaf .leaf) .leaf)) .leaf) (.node 0 3 1 1 (.node 5 3 1 1 (.node 6 3 1 1 (.node 2 3 1 1 (.node 0 2
  1 1 (.node 1 3 3 5 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.node 2 4 1 1 (.node 0 3 1 1
  (.node 6 3 1 1 (.node 3 5 1 1 (.node 4 3 1 1 (.node 5 1 8 3 .leaf (.node 5 6 1 1 .leaf (.node 5 2
  9 2 .leaf (.node 5 0 3 1 .leaf (.node 5 6 2 1 .leaf (.node 5 4 5 1 .leaf (.node 5 3 2 1 .leaf
  (.node 1 3 1 3 (.node 5 6 14 3 .leaf .leaf) .leaf)))))))) (.node 5 1 1 1 .leaf (.node 5 6 1 1
  .leaf (.node 5 2 2 1 .leaf .leaf)))) (.node 4 3 5 11 .leaf .leaf)) (.node 5 1 1 1 .leaf (.node 0 1
  1 1 (.node 3 4 1 1 (.node 5 6 3 1 .leaf .leaf) .leaf) .leaf))) (.node 5 1 1 1 .leaf (.node 0 1 1 1
  (.node 3 1 1 1 (.node 5 2 2 1 .leaf (.node 5 4 10 3 .leaf (.node 5 6 3 1 .leaf .leaf))) .leaf)
  .leaf))) (.node 0 3 1 1 (.node 6 3 1 1 (.node 3 5 1 1 (.node 2 5 1 1 (.node 5 6 1 1 .leaf (.node 5
  1 1 1 .leaf (.node 4 5 1 2 (.node 0 5 1 1 (.node 5 2 1 1 .leaf (.node 5 1 1 1 .leaf (.node 5 6 4 1
  .leaf (.node 5 3 2 1 (.node 4 5 2 3 .leaf .leaf) (.node 5 0 7 2 .leaf (.node 5 4 5 1 .leaf (.node
  5 1 3 1 .leaf (.node 5 2 5 2 .leaf (.node 5 6 5 1 .leaf (.node 5 0 9 1 .leaf (.node 5 4 6 1 .leaf
  (.node 5 3 2 1 .leaf (.node 2 3 1 2 (.node 5 1 7 2 .leaf .leaf) .leaf))))))))))))) .leaf) .leaf)))
  (.node 3 2 1 1 .leaf .leaf)) (.node 5 2 1 1 (.node 2 3 1 1 .leaf .leaf) (.node 1 2 1 1 .leaf
  .leaf))) (.node 2 5 1 1 (.node 5 1 8 3 .leaf (.node 2 3 1 1 (.node 6 2 1 1 (.node 1 2 1 3 .leaf
  .leaf) .leaf) (.node 6 2 1 1 (.node 0 1 3 1 (.node 5 4 9 2 .leaf (.node 6 5 1 2 (.node 5 3 16 3
  .leaf (.node 5 2 2 1 .leaf .leaf)) .leaf)) .leaf) .leaf))) .leaf)) (.node 5 2 2 1 .leaf (.node 5 1
  8 3 .leaf (.node 0 1 3 1 (.node 6 2 1 1 (.node 3 1 3 1 (.node 5 4 9 2 .leaf .leaf) .leaf) .leaf)
  .leaf)))))

set_option maxRecDepth 100000 in
theorem go7_24 :
    goR 16 323904 224 360 wt7 31680 part7_24 (cutL 6 0 1 1 6 (cutL 6 1 1 1 1 (cutL 0 4 1 2 4 (cutL 6
    4 1 1 6 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7)))))) = true := by
  decide +kernel

def part7_25 : Tree :=
  .node 0 3 1 1 (.node 2 4 1 1 (.node 3 5 1 1 (.node 5 1 1 1 .leaf (.node 5 4 10 3 .leaf (.node 0 1
  1 1 (.node 5 2 9 2 .leaf (.node 5 6 1 1 .leaf (.node 0 5 1 6 (.node 5 1 3 1 .leaf (.node 5 3 2 1
  .leaf (.node 5 4 25 2 .leaf (.node 5 2 11 1 .leaf (.node 0 5 1 8 (.node 5 6 2 1 .leaf .leaf)
  .leaf))))) .leaf))) .leaf))) (.node 6 3 1 1 (.node 4 3 4 9 .leaf .leaf) .leaf)) (.node 3 5 1 1
  (.node 2 5 1 1 (.node 0 5 1 1 (.node 5 1 1 1 (.node 3 6 1 1 (.node 6 2 5 3 .leaf .leaf) .leaf)
  (.node 4 5 1 2 (.node 5 0 2 1 (.node 3 6 2 3 .leaf .leaf) (.node 5 1 1 1 .leaf (.node 5 4 2 1
  .leaf (.node 6 5 1 1 (.node 5 2 1 1 (.node 6 3 1 1 .leaf .leaf) (.node 3 5 1 2 (.node 5 1 1 1
  (.node 2 3 1 1 .leaf .leaf) (.node 5 0 2 1 (.node 2 6 4 5 .leaf .leaf) (.node 5 4 2 1 (.node 2 6 4
  5 .leaf .leaf) (.node 5 2 5 2 (.node 2 3 1 1 (.node 3 6 1 2 .leaf .leaf) .leaf) (.node 0 1 1 1
  (.node 4 1 1 1 (.node 1 2 2 1 (.node 0 2 1 1 (.node 5 4 10 1 (.node 3 6 1 2 .leaf .leaf) (.node 4
  2 2 1 (.node 5 6 2 1 (.node 2 3 1 2 (.node 0 3 1 3 (.node 1 3 1 4 (.node 4 3 1 8 (.node 3 6 1 1
  (.node 6 2 15 2 .leaf (.node 1 6 1 14 (.node 6 4 2 1 .leaf (.node 0 6 1 13 (.node 6 4 71 2 .leaf
  .leaf) .leaf)) .leaf)) (.node 5 3 1 1 .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (.node 2 3 1 2
  (.node 0 3 1 3 (.node 1 3 1 4 (.node 5 3 2 1 (.node 6 3 1 1 .leaf .leaf) (.node 4 3 1 8 (.node 5 0
  17 1 .leaf (.node 5 1 17 1 .leaf (.node 5 2 9 1 .leaf (.node 5 4 49 1 .leaf (.node 6 5 1 1 (.node
  5 3 3 1 .leaf (.node 5 0 23 1 .leaf (.node 5 1 24 1 .leaf (.node 5 2 10 1 .leaf .leaf))))
  .leaf))))) .leaf)) .leaf) .leaf) (.node 2 6 1 2 .leaf .leaf))) (.node 5 6 2 1 .leaf .leaf)))
  (.node 5 6 2 1 .leaf (.node 5 4 10 1 .leaf .leaf))) (.node 5 6 2 1 .leaf (.node 3 6 1 1 .leaf
  .leaf))) .leaf) .leaf))))) (.node 6 3 1 1 .leaf (.node 1 5 1 1 .leaf .leaf)))) (.node 2 3 1 1
  .leaf .leaf))))) (.node 3 6 2 3 .leaf .leaf))) (.node 3 6 1 1 (.node 6 2 5 3 .leaf .leaf) .leaf))
  (.node 2 3 1 1 (.node 3 6 1 1 (.node 1 3 1 1 .leaf .leaf) .leaf) .leaf)) (.node 3 6 1 1 (.node 2 6
  1 1 (.node 5 6 2 3 .leaf .leaf) .leaf) (.node 3 2 1 1 .leaf (.node 3 1 5 3 .leaf (.node 0 2 1 1
  (.node 3 4 3 1 .leaf (.node 5 2 6 5 .leaf .leaf)) .leaf)))))) (.node 2 4 1 1 (.node 5 1 1 1 .leaf
  (.node 6 5 1 1 (.node 5 4 10 3 .leaf .leaf) .leaf)) (.node 2 5 1 1 (.node 5 1 1 1 .leaf (.node 5 4
  9 2 .leaf (.node 5 3 15 4 .leaf (.node 0 5 1 3 (.node 6 5 1 1 (.node 5 2 2 1 .leaf (.node 5 1 3 1
  .leaf (.node 0 1 1 1 (.node 5 3 5 1 .leaf (.node 5 4 11 1 .leaf (.node 5 6 2 1 .leaf (.node 5 3 20
  1 .leaf (.node 5 0 7 1 .leaf (.node 2 6 1 1 (.node 5 1 4 1 .leaf .leaf) .leaf)))))) .leaf)))
  .leaf) .leaf)))) (.node 6 2 6 5 .leaf .leaf)))

set_option maxRecDepth 100000 in
theorem go7_25 :
    goR 16 323904 224 360 wt7 31680 part7_25 (cutL 6 0 1 1 0 (cutL 6 1 1 1 1 (cutL 0 4 1 2 4 (cutL 6
    4 1 1 6 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7)))))) = true := by
  decide +kernel

def part7_26 : Tree :=
  .node 5 1 1 1 (.node 6 3 1 1 (.node 0 3 1 1 (.node 3 1 1 1 .leaf (.node 3 4 1 1 .leaf (.node 5 3 3
  4 (.node 2 1 5 4 .leaf .leaf) .leaf))) .leaf) .leaf) (.node 5 0 1 1 (.node 6 3 1 1 (.node 0 3 1 1
  (.node 5 3 1 1 (.node 3 4 1 1 .leaf (.node 1 3 3 4 .leaf .leaf)) .leaf) .leaf) .leaf) (.node 6 3 1
  1 (.node 0 3 1 1 (.node 3 5 1 1 (.node 2 5 1 1 (.node 0 5 1 1 (.node 6 5 1 2 (.node 5 4 1 1 (.node
  3 1 1 1 .leaf .leaf) (.node 5 1 2 1 (.node 1 2 1 1 (.node 5 3 3 5 .leaf .leaf) .leaf) (.node 5 4 1
  1 .leaf (.node 5 2 1 1 .leaf (.node 5 0 2 1 .leaf (.node 5 3 2 1 (.node 3 1 5 3 .leaf .leaf)
  (.node 5 6 7 2 .leaf (.node 5 4 3 1 .leaf (.node 5 2 5 2 .leaf (.node 2 1 1 2 .leaf (.node 5 0 4 1
  .leaf (.node 5 3 2 1 .leaf (.node 5 6 8 1 .leaf (.node 2 3 1 2 (.node 4 3 1 1 (.node 5 1 9 1 .leaf
  (.node 0 5 1 5 .leaf .leaf)) .leaf) .leaf)))))))))))))) (.node 3 1 1 1 .leaf .leaf)) (.node 3 1 1
  1 .leaf .leaf)) (.node 3 1 1 1 .leaf (.node 2 3 1 1 .leaf .leaf))) (.node 1 2 1 1 (.node 3 4 1 1
  (.node 2 5 1 1 .leaf .leaf) (.node 2 5 1 1 .leaf .leaf)) .leaf)) (.node 2 5 1 1 (.node 1 2 1 1
  (.node 5 6 3 1 .leaf (.node 5 4 8 3 .leaf (.node 5 0 5 2 .leaf (.node 5 3 3 1 .leaf (.node 5 2 1 1
  .leaf .leaf))))) .leaf) .leaf)) (.node 5 2 2 1 .leaf (.node 1 2 1 1 (.node 0 2 1 1 (.node 5 6 2 1
  .leaf (.node 5 3 3 1 .leaf (.node 5 4 8 3 .leaf .leaf))) .leaf) .leaf))))

set_option maxRecDepth 100000 in
theorem go7_26 :
    goR 16 323904 224 360 wt7 31680 part7_26 (cutL 4 1 1 1 4 (cutL 6 1 2 1 6 (cutL 6 4 1 1 4 (cutL 6
    2 1 1 2 (cutL 6 0 1 1 0 root7))))) = true := by
  decide +kernel

def part7_27 : Tree :=
  .node 4 0 1 1 (.node 5 0 1 1 (.node 6 3 1 1 (.node 3 5 1 1 .leaf (.node 0 3 1 1 (.node 4 3 1 1
  (.node 3 2 1 1 .leaf (.node 0 2 1 1 (.node 3 1 5 3 .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf)
  (.node 6 3 1 1 (.node 0 3 1 1 (.node 4 3 1 1 (.node 3 5 1 1 (.node 2 5 1 1 (.node 0 5 1 1 (.node 4
  5 1 1 (.node 6 5 1 2 (.node 1 5 1 2 (.node 5 2 1 1 .leaf (.node 5 4 4 1 .leaf (.node 5 0 11 3
  .leaf (.node 5 3 2 1 .leaf (.node 5 6 7 2 .leaf (.node 1 5 1 3 (.node 5 2 5 2 .leaf (.node 5 4 5 1
  .leaf (.node 5 0 13 1 .leaf (.node 5 3 2 1 .leaf (.node 2 3 1 2 (.node 6 5 1 9 (.node 5 1 7 2
  .leaf .leaf) .leaf) .leaf))))) .leaf)))))) .leaf) .leaf) .leaf) .leaf) (.node 2 3 1 1 .leaf
  .leaf)) (.node 3 2 1 1 .leaf (.node 1 2 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf))) (.node 2 5 1 1
  (.node 5 6 3 1 .leaf (.node 2 3 1 1 (.node 5 1 8 3 .leaf (.node 4 5 1 3 (.node 5 3 15 4 .leaf
  (.node 5 0 3 1 .leaf .leaf)) .leaf)) (.node 5 1 8 3 .leaf (.node 4 5 1 3 (.node 5 0 3 1 .leaf
  (.node 5 3 16 3 .leaf (.node 5 2 2 1 .leaf .leaf))) .leaf)))) .leaf)) (.node 5 2 2 1 .leaf (.node
  5 6 3 1 .leaf (.node 5 1 8 3 .leaf (.node 4 5 1 3 (.node 0 2 1 1 (.node 5 3 3 1 .leaf .leaf)
  .leaf) .leaf))))) (.node 2 5 1 2 (.node 0 2 1 1 (.node 5 6 2 1 .leaf (.node 3 5 1 3 (.node 5 1 8 3
  .leaf (.node 5 4 3 1 .leaf .leaf)) .leaf)) .leaf) .leaf))) (.node 6 3 1 1 (.node 0 3 1 1 (.node 3
  5 1 1 (.node 2 5 1 1 (.node 5 0 1 1 (.node 3 4 1 1 (.node 2 4 1 1 .leaf .leaf) .leaf) (.node 6 5 1
  2 (.node 5 1 1 1 (.node 1 3 1 1 .leaf .leaf) (.node 5 0 2 1 .leaf (.node 5 1 1 1 .leaf (.node 4 5
  1 1 (.node 5 2 1 1 (.node 4 3 1 1 .leaf (.node 4 2 1 1 .leaf .leaf)) (.node 5 3 2 1 (.node 4 3 1 1
  .leaf (.node 2 5 1 1 .leaf .leaf)) (.node 5 6 7 2 (.node 2 3 1 1 (.node 4 6 7 4 .leaf .leaf)
  .leaf) (.node 5 1 1 1 (.node 2 4 4 5 .leaf .leaf) (.node 5 0 2 1 (.node 2 4 4 5 .leaf .leaf)
  (.node 5 2 5 2 (.node 2 3 1 1 (.node 4 5 13 3 .leaf .leaf) .leaf) (.node 5 1 4 1 (.node 2 3 1 2
  (.node 4 3 2 1 .leaf .leaf) .leaf) (.node 6 2 1 1 (.node 0 2 2 1 (.node 1 2 2 1 (.node 5 4 2 1
  (.node 6 3 1 2 (.node 2 3 1 2 (.node 0 3 1 2 (.node 1 3 1 4 (.node 4 3 2 1 (.node 3 5 1 1 .leaf
  .leaf) (.node 4 2 23 3 .leaf (.node 4 0 13 1 .leaf (.node 6 4 1 13 (.node 1 4 1 18 .leaf .leaf)
  .leaf)))) .leaf) .leaf) .leaf) .leaf) (.node 6 3 1 2 (.node 2 3 1 2 (.node 0 3 1 2 (.node 5 3 2 1
  (.node 3 4 1 1 (.node 4 0 22 3 .leaf .leaf) .leaf) (.node 5 0 17 1 (.node 4 0 22 3 .leaf .leaf)
  (.node 6 5 1 16 (.node 5 2 9 1 .leaf (.node 5 1 11 1 .leaf (.node 5 0 24 1 .leaf (.node 1 3 1 4
  (.node 5 3 3 1 .leaf (.node 5 4 1 1 .leaf (.node 5 6 22 1 .leaf (.node 5 2 10 1 .leaf (.node 5 1
  20 1 .leaf .leaf))))) .leaf)))) .leaf))) .leaf) .leaf) .leaf)) (.node 5 4 2 1 .leaf .leaf)) (.node
  5 4 2 1 .leaf .leaf)) (.node 5 4 2 1 .leaf .leaf))))))))) (.node 2 3 1 1 .leaf .leaf))))) (.node 4
  6 2 1 .leaf (.node 1 3 1 1 .leaf .leaf)))) (.node 2 3 1 1 (.node 3 4 1 1 (.node 4 6 2 1 .leaf
  (.node 1 4 1 2 .leaf .leaf)) .leaf) .leaf)) (.node 4 3 1 1 (.node 3 2 1 1 .leaf (.node 1 2 1 1
  (.node 3 6 2 1 .leaf (.node 0 3 3 7 .leaf .leaf)) .leaf)) (.node 2 4 1 1 (.node 4 5 3 2 .leaf
  .leaf) .leaf))) (.node 2 5 1 1 (.node 5 3 1 1 .leaf (.node 6 5 1 2 (.node 5 1 8 3 .leaf (.node 5 0
  3 1 .leaf (.node 4 5 1 1 (.node 5 2 1 1 .leaf (.node 5 3 4 1 .leaf (.node 5 6 7 2 .leaf (.node 5 1
  10 1 .leaf (.node 5 2 5 2 .leaf (.node 5 0 7 2 .leaf (.node 4 5 1 2 (.node 5 3 5 1 .leaf (.node 5
  6 9 1 .leaf .leaf)) .leaf))))))) .leaf))) .leaf)) (.node 4 2 6 5 .leaf .leaf))) (.node 2 5 1 1
  (.node 6 5 1 1 (.node 3 5 1 2 (.node 4 5 1 1 (.node 1 5 1 2 (.node 5 0 3 1 .leaf (.node 5 2 1 1
  .leaf (.node 5 6 2 1 .leaf (.node 5 3 7 2 .leaf (.node 5 1 3 1 .leaf (.node 5 2 5 2 .leaf (.node 5
  0 7 2 .leaf (.node 5 4 2 1 .leaf (.node 5 6 3 1 .leaf .leaf))))))))) .leaf) .leaf) .leaf) .leaf)
  (.node 4 2 6 5 .leaf .leaf)))

set_option maxRecDepth 100000 in
theorem go7_27 :
    goR 16 323904 224 360 wt7 31680 part7_27 (cutL 4 1 1 1 1 (cutL 6 1 2 1 6 (cutL 6 4 1 1 4 (cutL 6
    2 1 1 2 (cutL 6 0 1 1 0 root7))))) = true := by
  decide +kernel

def part7_28 : Tree :=
  .node 1 3 1 1 (.node 5 0 1 1 (.node 0 3 1 1 (.node 5 3 1 1 (.node 2 3 1 1 (.node 4 3 1 1 (.node 6
  3 1 1 .leaf (.node 6 2 1 1 .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (.node 0 3 1 1 (.node 3 5 1 1
  (.node 2 5 1 1 (.node 0 5 1 1 (.node 1 5 1 2 (.node 6 5 1 2 (.node 4 5 1 2 (.node 5 3 2 1 (.node 0
  1 1 1 (.node 4 1 1 1 (.node 6 1 1 1 (.node 5 2 2 3 (.node 2 3 1 1 .leaf .leaf) (.node 4 3 3 11
  (.node 6 3 1 1 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) (.node 5 2 1 1 (.node 4 3 1 1 (.node 6 3
  1 1 .leaf .leaf) .leaf) (.node 5 0 2 1 (.node 4 3 1 1 (.node 6 3 1 1 .leaf .leaf) .leaf) (.node 5
  1 7 2 (.node 4 3 1 1 (.node 6 3 1 1 .leaf .leaf) .leaf) (.node 6 5 1 4 (.node 4 3 1 1 (.node 5 0 1
  1 .leaf (.node 6 3 1 1 (.node 5 2 5 2 .leaf (.node 0 1 2 1 (.node 4 5 1 5 (.node 3 5 1 2 (.node 5
  0 16 1 .leaf (.node 5 1 9 1 .leaf (.node 5 6 6 1 .leaf (.node 5 2 5 1 .leaf .leaf)))) .leaf)
  .leaf) .leaf)) (.node 2 3 1 1 .leaf .leaf))) (.node 2 3 1 1 .leaf .leaf)) (.node 3 6 6 5 .leaf
  (.node 4 3 1 1 .leaf .leaf))))))) (.node 4 1 1 1 (.node 5 3 1 2 (.node 2 3 1 1 .leaf .leaf) .leaf)
  .leaf)) (.node 2 3 1 1 (.node 3 6 5 3 .leaf .leaf) .leaf)) (.node 1 2 1 1 (.node 4 3 2 3 (.node 6
  3 1 1 .leaf .leaf) .leaf) .leaf)) (.node 2 3 1 1 (.node 4 3 2 3 (.node 6 3 1 1 .leaf .leaf) .leaf)
  .leaf)) (.node 2 3 1 1 (.node 5 3 1 1 (.node 4 3 1 1 (.node 6 3 1 1 .leaf .leaf) .leaf) .leaf)
  .leaf)) (.node 0 2 1 1 (.node 4 2 1 1 (.node 6 3 1 1 (.node 3 4 2 1 (.node 2 5 1 1 .leaf .leaf)
  .leaf) (.node 2 5 1 1 (.node 1 5 1 2 (.node 5 6 5 3 .leaf .leaf) .leaf) .leaf)) (.node 3 6 1 1
  .leaf (.node 4 1 1 1 (.node 3 2 3 1 .leaf (.node 3 4 11 3 .leaf .leaf)) .leaf))) (.node 3 6 1 1
  .leaf (.node 4 3 1 1 .leaf .leaf)))) (.node 5 2 2 1 .leaf (.node 5 1 3 1 .leaf (.node 5 6 3 1
  .leaf (.node 4 5 1 3 (.node 0 1 1 1 (.node 3 5 1 3 .leaf .leaf) .leaf) .leaf)))))) (.node 5 0 1 1
  .leaf (.node 5 2 2 1 .leaf (.node 1 5 1 2 (.node 0 2 1 1 (.node 5 3 3 1 .leaf (.node 5 6 3 1 .leaf
  (.node 5 4 3 1 .leaf .leaf))) .leaf) .leaf)))

set_option maxRecDepth 100000 in
theorem go7_28 :
    goR 16 323904 224 360 wt7 31680 part7_28 (cutL 4 0 1 1 4 (cutL 6 3 1 1 6 (cutL 6 0 2 1 6 (cutL 6
    1 2 1 1 (cutL 6 4 1 1 4 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7))))))) = true := by
  decide +kernel

def part7_29 : Tree :=
  .node 1 3 1 1 (.node 0 3 1 1 (.node 6 3 1 1 (.node 3 5 1 1 (.node 2 5 1 1 (.node 0 5 1 1 (.node 1
  5 1 2 (.node 6 5 1 3 (.node 5 0 2 1 .leaf (.node 4 5 1 1 (.node 5 2 1 1 (.node 3 4 1 1 .leaf
  .leaf) (.node 3 5 1 2 (.node 5 1 2 1 .leaf (.node 5 0 2 1 .leaf (.node 5 6 5 1 .leaf (.node 5 2 5
  2 (.node 4 2 5 4 .leaf (.node 4 5 13 3 .leaf .leaf)) (.node 0 1 1 1 (.node 6 1 1 1 (.node 1 2 2 1
  (.node 0 2 1 1 (.node 6 2 1 1 (.node 4 5 1 2 (.node 2 3 1 2 (.node 5 3 2 1 (.node 4 3 1 1 .leaf
  .leaf) (.node 1 3 1 2 (.node 5 0 14 1 .leaf (.node 5 6 14 1 .leaf (.node 5 1 16 1 .leaf (.node 5 2
  9 1 .leaf (.node 6 3 1 1 (.node 0 3 1 2 (.node 5 3 3 1 .leaf (.node 5 4 1 1 .leaf (.node 5 6 21 1
  .leaf (.node 5 0 23 1 .leaf (.node 5 1 21 1 .leaf (.node 5 2 10 1 .leaf .leaf)))))) .leaf)
  .leaf))))) .leaf)) .leaf) (.node 2 3 1 2 (.node 3 4 1 2 (.node 2 4 1 8 (.node 1 4 1 9 .leaf .leaf)
  .leaf) (.node 5 3 1 1 .leaf .leaf)) .leaf)) .leaf) (.node 4 5 1 2 .leaf .leaf)) (.node 4 5 1 2
  .leaf .leaf)) .leaf) .leaf))))) (.node 3 4 1 1 .leaf .leaf))) .leaf)) (.node 4 6 3 1 .leaf .leaf))
  (.node 3 4 1 1 (.node 4 1 2 1 .leaf .leaf) .leaf)) (.node 3 4 1 1 (.node 4 1 2 1 .leaf .leaf)
  .leaf)) (.node 2 4 1 1 (.node 3 4 1 1 (.node 4 1 2 1 .leaf .leaf) .leaf) .leaf)) (.node 3 4 1 1
  (.node 2 4 1 1 (.node 4 5 3 2 .leaf .leaf) .leaf) (.node 3 2 1 1 .leaf (.node 1 3 1 2 (.node 0 3 2
  5 .leaf .leaf) .leaf)))) (.node 2 5 1 1 (.node 0 5 1 1 (.node 5 6 1 1 (.node 4 1 2 1 .leaf .leaf)
  (.node 5 3 1 1 .leaf (.node 1 5 1 2 (.node 4 5 1 1 (.node 6 5 1 1 (.node 2 3 1 1 (.node 0 5 1 2
  (.node 5 3 9 2 .leaf (.node 5 2 6 1 .leaf (.node 5 1 7 2 .leaf (.node 6 5 1 4 (.node 5 0 5 1 .leaf
  (.node 5 4 2 1 .leaf .leaf)) .leaf)))) .leaf) (.node 5 2 1 1 .leaf (.node 5 0 4 1 .leaf (.node 5 3
  6 1 .leaf (.node 6 5 1 4 (.node 5 1 7 2 .leaf (.node 5 2 5 2 .leaf (.node 5 4 2 1 .leaf (.node 5 0
  5 1 .leaf (.node 5 3 8 1 .leaf .leaf))))) .leaf))))) .leaf) (.node 4 2 5 3 .leaf .leaf)) .leaf)))
  (.node 4 1 2 1 .leaf .leaf)) (.node 2 3 1 1 (.node 4 1 2 1 .leaf .leaf) .leaf))) (.node 2 5 1 1
  (.node 1 5 1 2 (.node 5 6 3 1 .leaf (.node 0 2 1 1 (.node 5 3 15 4 .leaf (.node 4 5 1 1 (.node 5 0
  9 2 .leaf (.node 5 2 2 1 .leaf (.node 5 1 7 2 .leaf (.node 5 6 9 2 .leaf (.node 5 3 19 1 .leaf
  (.node 5 0 11 1 .leaf (.node 5 4 2 1 .leaf (.node 5 2 3 1 .leaf .leaf)))))))) .leaf)) .leaf))
  .leaf) .leaf)) (.node 2 5 1 1 (.node 1 2 1 1 (.node 5 3 3 1 .leaf (.node 0 2 1 1 (.node 5 6 3 1
  .leaf (.node 5 4 1 1 .leaf (.node 5 1 11 3 .leaf (.node 2 4 1 1 (.node 5 0 9 2 .leaf (.node 5 6 9
  2 .leaf (.node 5 3 4 1 .leaf (.node 5 2 3 1 .leaf (.node 5 1 13 1 .leaf (.node 5 0 11 1 .leaf
  (.node 5 4 2 1 .leaf .leaf))))))) .leaf)))) .leaf)) .leaf) (.node 4 2 6 5 .leaf .leaf))

set_option maxRecDepth 100000 in
theorem go7_29 :
    goR 16 323904 224 360 wt7 31680 part7_29 (cutL 4 0 1 1 0 (cutL 6 3 1 1 6 (cutL 6 0 2 1 6 (cutL 6
    1 2 1 1 (cutL 6 4 1 1 4 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7))))))) = true := by
  decide +kernel

def part7_30 : Tree :=
  .node 4 0 1 1 (.node 5 0 1 1 .leaf (.node 6 2 1 1 (.node 5 2 2 1 .leaf (.node 5 1 2 1 .leaf (.node
  0 1 1 1 (.node 6 5 2 7 (.node 3 5 1 3 .leaf .leaf) .leaf) .leaf))) .leaf)) (.node 6 2 1 1 (.node 2
  5 1 1 (.node 1 2 1 1 (.node 5 6 7 2 .leaf (.node 0 2 1 1 (.node 5 3 3 1 .leaf (.node 4 5 1 1
  (.node 5 1 7 2 .leaf (.node 2 4 1 1 (.node 5 0 9 2 .leaf (.node 5 6 9 1 .leaf (.node 5 3 9 2 .leaf
  (.node 5 2 3 1 .leaf (.node 5 1 9 1 .leaf (.node 5 0 11 1 .leaf (.node 5 4 2 1 .leaf .leaf)))))))
  .leaf)) .leaf)) .leaf)) .leaf) .leaf) .leaf)

set_option maxRecDepth 100000 in
theorem go7_30 :
    goR 16 323904 224 360 wt7 31680 part7_30 (cutL 6 3 1 1 3 (cutL 6 0 2 1 6 (cutL 6 1 2 1 1 (cutL 6
    4 1 1 4 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7)))))) = true := by
  decide +kernel

def part7_31 : Tree :=
  .node 1 3 1 1 (.node 0 3 1 1 (.node 3 5 1 1 (.node 2 5 1 1 (.node 5 0 1 1 (.node 3 4 1 1 (.node 4
  1 2 1 .leaf .leaf) .leaf) (.node 5 1 2 1 (.node 4 1 2 1 .leaf .leaf) (.node 5 0 2 1 .leaf (.node 6
  5 1 1 (.node 4 5 1 1 (.node 5 2 1 1 (.node 4 3 1 1 .leaf .leaf) (.node 5 3 2 1 (.node 4 3 1 1
  .leaf .leaf) (.node 5 1 7 2 .leaf (.node 5 0 16 3 .leaf (.node 5 6 5 2 (.node 4 2 5 4 .leaf .leaf)
  (.node 5 2 5 2 (.node 4 2 5 4 .leaf .leaf) (.node 1 2 1 1 (.node 0 2 2 3 (.node 0 1 1 3 (.node 4 5
  1 2 (.node 5 3 2 1 (.node 3 4 1 1 (.node 6 2 1 1 (.node 4 5 1 1 .leaf .leaf) (.node 4 0 37 1 .leaf
  (.node 4 1 6 1 .leaf .leaf))) .leaf) (.node 5 6 5 1 (.node 6 2 1 1 (.node 4 0 37 1 .leaf (.node 4
  1 6 1 .leaf (.node 4 2 3 1 .leaf .leaf))) (.node 1 4 1 2 (.node 4 0 37 1 .leaf (.node 6 4 2 3
  .leaf .leaf)) .leaf)) (.node 1 4 1 2 (.node 2 4 1 2 (.node 5 0 85 1 .leaf (.node 5 1 16 1 .leaf
  (.node 5 2 7 1 .leaf (.node 0 4 1 6 (.node 5 3 3 1 .leaf (.node 3 4 1 1 (.node 6 4 1 2 (.node 5 0
  114 1 .leaf (.node 5 4 1 1 .leaf (.node 5 1 18 1 .leaf (.node 6 5 1 4 (.node 5 2 6 1 .leaf (.node
  5 0 78 1 .leaf (.node 5 1 10 1 .leaf (.node 5 3 2 1 .leaf (.node 4 0 12 1 .leaf (.node 5 6 2 1
  .leaf .leaf)))))) .leaf)))) .leaf) .leaf)) .leaf)))) (.node 5 0 85 1 .leaf (.node 5 2 5 1 .leaf
  .leaf))) (.node 5 0 85 1 .leaf (.node 5 1 13 1 .leaf (.node 5 2 5 1 .leaf .leaf)))))) (.node 2 6 1
  1 (.node 1 4 1 2 (.node 4 3 2 1 (.node 3 5 1 1 .leaf .leaf) (.node 2 4 1 4 (.node 6 4 1 2 (.node 0
  4 1 68 .leaf .leaf) .leaf) .leaf)) (.node 3 5 1 1 (.node 6 5 2 3 .leaf .leaf) .leaf)) (.node 1 3 1
  2 (.node 2 3 1 2 (.node 4 3 2 1 .leaf (.node 0 4 1 68 (.node 4 1 14 1 .leaf .leaf) .leaf)) .leaf)
  .leaf))) .leaf) .leaf) .leaf))))))) .leaf) .leaf)))) (.node 2 4 1 1 (.node 3 4 1 1 (.node 4 1 2 1
  .leaf .leaf) .leaf) .leaf)) (.node 4 3 1 1 (.node 6 3 2 3 .leaf .leaf) (.node 2 4 1 1 (.node 4 1 2
  1 .leaf .leaf) .leaf))) (.node 2 5 1 1 (.node 5 0 1 1 (.node 4 1 2 1 .leaf .leaf) (.node 5 3 1 1
  (.node 4 1 2 1 .leaf .leaf) (.node 5 1 2 1 (.node 4 1 2 1 .leaf .leaf) (.node 6 5 1 1 (.node 5 4 1
  1 (.node 4 2 5 3 .leaf .leaf) (.node 0 5 1 1 (.node 3 5 1 2 (.node 5 2 1 1 .leaf (.node 5 1 7 2
  .leaf (.node 5 0 1 1 .leaf (.node 5 0 2 1 .leaf (.node 5 3 16 3 .leaf (.node 5 6 5 2 (.node 6 2 1
  1 .leaf .leaf) (.node 5 2 5 2 (.node 2 4 4 5 .leaf .leaf) (.node 0 2 2 1 (.node 1 2 1 1 (.node 3 2
  2 3 (.node 0 1 1 1 (.node 3 1 1 3 (.node 2 6 1 1 (.node 5 4 2 1 (.node 1 6 1 1 (.node 0 6 1 2
  (.node 2 4 1 4 (.node 6 4 1 2 (.node 1 4 1 8 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node 5 6 5
  1 (.node 6 4 2 3 (.node 0 4 2 21 .leaf .leaf) .leaf) (.node 1 6 1 1 (.node 0 6 1 2 (.node 5 3 85 1
  .leaf (.node 5 0 35 1 .leaf (.node 5 1 18 1 .leaf (.node 5 2 10 1 .leaf (.node 6 4 1 2 (.node 5 3
  114 1 .leaf (.node 5 4 1 1 .leaf (.node 6 5 1 4 (.node 2 4 1 4 (.node 5 0 36 1 .leaf (.node 5 1 18
  1 .leaf (.node 5 3 72 1 .leaf (.node 5 2 10 1 .leaf (.node 5 0 22 1 .leaf (.node 5 1 10 1 .leaf
  (.node 6 5 1 2 .leaf .leaf))))))) .leaf) .leaf))) .leaf))))) .leaf) .leaf))) (.node 5 4 2 1 .leaf
  .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)))))))) .leaf) .leaf)) .leaf)))) (.node 2 4 1 1 (.node 4
  1 2 1 .leaf .leaf) .leaf))) (.node 2 5 1 1 (.node 1 5 1 1 (.node 5 3 2 1 (.node 2 4 1 1 (.node 4 3
  2 1 .leaf .leaf) .leaf) (.node 5 0 2 1 (.node 4 0 9 4 .leaf .leaf) (.node 6 5 1 1 (.node 5 4 1 1
  .leaf (.node 5 2 1 1 (.node 4 1 1 1 .leaf .leaf) (.node 5 1 2 1 (.node 4 1 1 1 .leaf .leaf) (.node
  5 3 7 2 .leaf (.node 5 0 1 1 .leaf (.node 5 6 2 1 (.node 4 2 5 4 .leaf .leaf) (.node 5 0 2 1 .leaf
  (.node 1 2 1 1 (.node 5 2 5 2 .leaf (.node 5 1 5 1 .leaf (.node 0 2 2 1 (.node 2 6 1 2 (.node 3 2
  1 1 (.node 6 0 2 1 .leaf (.node 1 6 1 2 (.node 5 4 2 1 (.node 6 4 1 1 (.node 0 4 1 13 (.node 4 3
  13 1 .leaf (.node 2 4 3 23 .leaf .leaf)) .leaf) .leaf) (.node 5 6 3 1 (.node 6 4 1 1 .leaf .leaf)
  (.node 0 5 1 17 (.node 5 3 17 1 .leaf (.node 2 5 1 9 (.node 1 5 1 9 (.node 6 4 1 1 (.node 5 0 20 1
  .leaf (.node 5 3 21 1 .leaf (.node 5 4 1 1 .leaf (.node 5 2 8 1 .leaf (.node 6 5 1 2 (.node 5 1 8
  1 .leaf (.node 5 0 14 1 .leaf (.node 5 3 12 1 .leaf (.node 5 2 6 1 .leaf (.node 2 4 1 4 (.node 1 4
  1 4 (.node 6 5 1 1 .leaf .leaf) .leaf) .leaf))))) .leaf))))) .leaf) .leaf) .leaf)) .leaf)))
  .leaf)) .leaf) .leaf) .leaf))) .leaf)))))))) (.node 2 4 3 5 .leaf .leaf)))) (.node 1 2 1 1 (.node
  6 4 1 1 (.node 4 3 2 1 .leaf .leaf) .leaf) .leaf)) (.node 2 4 1 1 (.node 4 1 7 5 .leaf (.node 4 3
  2 1 .leaf .leaf)) .leaf))

set_option maxRecDepth 100000 in
theorem go7_31 :
    goR 16 323904 224 360 wt7 31680 part7_31 (cutL 0 3 1 1 0 (cutL 6 3 2 1 6 (cutL 6 0 2 1 0 (cutL 6
    1 2 1 1 (cutL 6 4 1 1 4 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7))))))) = true := by
  decide +kernel

def part7_32 : Tree :=
  .node 0 2 1 1 (.node 2 5 1 1 (.node 1 5 1 1 (.node 0 5 1 2 (.node 5 3 2 1 (.node 4 3 9 4 .leaf
  .leaf) (.node 6 5 1 1 (.node 4 5 1 1 (.node 5 2 1 1 (.node 4 2 1 1 .leaf .leaf) (.node 5 3 1 1
  .leaf (.node 3 1 1 1 (.node 5 0 2 1 .leaf (.node 5 1 2 1 (.node 4 1 1 1 .leaf .leaf) (.node 5 3 6
  1 .leaf (.node 5 6 2 1 (.node 4 2 5 4 .leaf .leaf) (.node 5 0 2 1 .leaf (.node 5 2 5 2 .leaf
  (.node 1 2 2 1 (.node 0 6 1 2 (.node 3 2 1 1 (.node 2 6 1 2 (.node 5 4 2 1 (.node 6 4 1 1 (.node 6
  1 4 1 .leaf (.node 3 4 4 37 .leaf .leaf)) (.node 5 1 4 1 .leaf .leaf)) (.node 1 6 1 4 (.node 0 1 2
  1 (.node 6 5 1 3 (.node 3 6 1 3 (.node 5 0 33 1 .leaf (.node 1 5 1 17 (.node 2 5 1 11 (.node 5 3
  20 1 .leaf (.node 5 0 36 1 .leaf (.node 5 4 1 1 .leaf (.node 5 1 20 1 .leaf (.node 5 6 2 1 .leaf
  (.node 5 2 8 1 .leaf (.node 5 3 15 1 .leaf (.node 5 0 26 1 .leaf (.node 6 4 1 1 (.node 2 4 1 4
  (.node 5 1 12 1 .leaf .leaf) .leaf) .leaf))))))))) .leaf) .leaf)) .leaf) (.node 6 4 1 1 .leaf
  .leaf)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf))))))) .leaf))) .leaf) .leaf)) (.node 4 0 8 3
  .leaf .leaf)) (.node 1 2 1 1 (.node 4 0 8 3 .leaf .leaf) .leaf)) (.node 4 2 6 5 .leaf (.node 4 1 7
  5 .leaf .leaf))) (.node 5 0 9 5 .leaf (.node 5 1 2 1 .leaf (.node 5 6 1 1 .leaf (.node 5 2 7 2
  .leaf (.node 5 3 3 1 .leaf (.node 4 5 1 1 (.node 5 0 16 1 .leaf (.node 5 6 2 1 .leaf .leaf))
  .leaf))))))

set_option maxRecDepth 100000 in
theorem go7_32 :
    goR 16 323904 224 360 wt7 31680 part7_32 (cutL 0 3 1 1 3 (cutL 6 3 2 1 6 (cutL 6 0 2 1 0 (cutL 6
    1 2 1 1 (cutL 6 4 1 1 4 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7))))))) = true := by
  decide +kernel

def part7_33 : Tree :=
  .node 6 2 2 1 (.node 0 2 1 1 (.node 1 5 1 1 (.node 2 5 1 1 (.node 6 5 1 1 (.node 0 5 1 2 (.node 4
  5 1 1 (.node 3 5 1 1 (.node 5 2 1 1 .leaf (.node 5 6 1 1 .leaf (.node 5 1 2 1 .leaf (.node 5 0 4 1
  .leaf (.node 5 3 2 1 .leaf (.node 5 2 5 2 .leaf (.node 5 6 3 1 .leaf (.node 1 3 1 1 (.node 0 1 1 1
  (.node 5 4 2 1 (.node 3 4 1 1 .leaf .leaf) (.node 3 4 1 1 (.node 5 0 10 1 .leaf (.node 1 5 1 5
  (.node 6 4 1 1 (.node 5 2 5 1 .leaf (.node 5 3 3 1 .leaf (.node 2 3 1 2 (.node 6 3 1 1 (.node 5 0
  10 1 .leaf (.node 1 5 1 5 (.node 6 5 1 5 (.node 5 4 1 1 .leaf (.node 0 4 1 2 (.node 5 2 10 1 .leaf
  (.node 5 3 3 1 .leaf (.node 5 6 4 1 .leaf (.node 1 4 1 2 (.node 5 0 9 1 .leaf (.node 5 4 1 1 .leaf
  (.node 5 1 4 1 .leaf (.node 0 3 1 2 (.node 5 2 4 1 .leaf (.node 5 3 2 1 .leaf (.node 5 0 8 1 .leaf
  (.node 5 1 3 1 .leaf (.node 5 6 3 1 .leaf .leaf))))) .leaf)))) .leaf)))) .leaf)) .leaf) .leaf))
  .leaf) .leaf))) .leaf) .leaf)) .leaf)) .leaf) .leaf)))))))) .leaf) .leaf) .leaf) .leaf) (.node 4 2
  5 4 .leaf .leaf)) (.node 4 2 5 4 .leaf .leaf)) (.node 0 5 1 1 (.node 1 5 1 1 (.node 6 5 1 1 (.node
  3 5 1 1 (.node 2 5 1 2 (.node 4 5 1 1 (.node 0 1 1 1 (.node 5 6 1 1 .leaf (.node 1 6 1 1 (.node 5
  0 17 4 .leaf (.node 5 2 4 1 .leaf (.node 5 1 5 1 .leaf (.node 5 3 2 1 .leaf (.node 5 6 3 1 .leaf
  (.node 0 6 1 8 (.node 3 2 2 1 .leaf (.node 5 4 2 1 .leaf (.node 3 4 1 1 (.node 6 4 1 1 (.node 5 2
  9 1 .leaf (.node 0 5 1 47 (.node 5 1 5 1 .leaf (.node 5 3 3 1 .leaf (.node 5 6 3 1 .leaf (.node 5
  2 10 1 .leaf (.node 5 1 6 1 .leaf (.node 5 0 44 1 .leaf (.node 5 4 1 1 .leaf (.node 5 3 3 1 .leaf
  (.node 6 5 1 3 (.node 6 3 1 1 (.node 1 3 1 2 (.node 0 3 1 16 (.node 5 2 7 1 .leaf (.node 5 4 1 1
  .leaf (.node 5 2 5 1 .leaf (.node 5 0 40 1 .leaf (.node 5 1 5 1 .leaf (.node 5 3 2 1 .leaf (.node
  5 6 3 1 .leaf .leaf))))))) .leaf) .leaf) .leaf) .leaf))))))))) .leaf)) .leaf) .leaf))) .leaf))))))
  .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node 0 4 2 3 .leaf .leaf))) (.node 6 1 2 1
  (.node 0 5 1 1 (.node 1 2 1 1 (.node 6 5 1 1 (.node 4 5 1 1 (.node 3 5 1 1 (.node 2 5 1 1 (.node 0
  3 1 1 (.node 6 3 1 1 (.node 5 1 13 4 .leaf (.node 5 2 2 1 .leaf (.node 5 0 4 1 .leaf (.node 5 6 11
  3 .leaf (.node 5 1 19 1 .leaf (.node 5 3 2 1 .leaf (.node 5 4 2 1 .leaf (.node 2 5 1 3 (.node 5 0
  5 1 .leaf (.node 5 6 16 1 .leaf (.node 3 4 1 1 (.node 2 4 1 1 (.node 5 1 20 1 .leaf (.node 5 3 3 1
  .leaf (.node 5 0 6 1 .leaf (.node 5 6 15 1 .leaf (.node 2 3 1 1 (.node 5 1 28 1 .leaf (.node 5 4 1
  1 .leaf (.node 5 2 5 1 .leaf (.node 5 3 3 1 .leaf (.node 0 2 1 1 (.node 6 4 1 6 (.node 6 2 1 3
  (.node 1 3 1 8 (.node 0 4 1 2 (.node 5 4 1 1 .leaf (.node 5 6 21 1 .leaf (.node 5 2 3 1 .leaf
  (.node 5 0 7 1 .leaf (.node 5 1 20 1 .leaf (.node 5 3 2 1 .leaf (.node 5 2 4 1 .leaf (.node 5 6 18
  1 .leaf .leaf)))))))) .leaf) .leaf) .leaf) .leaf) .leaf))))) .leaf))))) .leaf) .leaf)))
  .leaf)))))))) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node 6 0 2 1 (.node 5 0 7
  4 .leaf (.node 5 1 1 1 .leaf (.node 5 3 1 1 .leaf (.node 2 5 1 1 (.node 1 3 1 1 (.node 5 2 1 1
  .leaf (.node 5 6 7 4 .leaf (.node 4 5 1 1 (.node 3 4 1 1 (.node 5 1 11 3 .leaf (.node 0 1 3 4
  (.node 5 6 11 1 .leaf (.node 5 3 3 1 .leaf (.node 2 3 1 1 (.node 6 2 1 4 (.node 1 2 1 3 (.node 5 0
  91 1 .leaf (.node 5 4 2 1 .leaf (.node 1 5 1 31 (.node 6 1 3 4 (.node 2 5 1 6 (.node 5 3 3 1 .leaf
  (.node 0 2 1 24 (.node 5 6 246 1 .leaf (.node 5 0 228 1 .leaf (.node 5 1 33 1 .leaf (.node 2 4 1 1
  (.node 6 3 1 12 (.node 5 4 1 1 .leaf (.node 2 5 1 6 (.node 5 3 3 1 .leaf (.node 5 6 204 1 .leaf
  (.node 1 4 1 9 (.node 5 0 156 1 .leaf (.node 5 4 1 1 .leaf (.node 5 3 2 1 .leaf (.node 5 2 4 1
  .leaf (.node 5 1 24 1 .leaf (.node 5 6 132 1 .leaf (.node 5 0 108 1 .leaf (.node 5 2 4 1 .leaf
  (.node 5 3 1 1 .leaf (.node 5 1 18 1 .leaf (.node 5 6 108 1 .leaf .leaf))))))))))) .leaf)))
  .leaf)) .leaf) .leaf)))) .leaf)) .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf))) .leaf)) .leaf)
  .leaf))) .leaf) .leaf)))) .leaf))

set_option maxRecDepth 100000 in
theorem go7_33 :
    goR 16 323904 224 360 wt7 31680 part7_33 (cutL 6 3 2 1 3 (cutL 6 0 2 1 0 (cutL 6 1 2 1 1 (cutL 6
    4 1 1 4 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7)))))) = true := by
  decide +kernel

end Shepp.Small.Fast
