import Shepp.Small.CertificateSevenRoot

/-!
# The certificate for seven magnitudes, part 2 of 3

The tree has 3801 leaves. It is cut into 34 parts, which are checked one by one, because the kernel keeps
all numbers of a theorem in memory until it is done with it. `part7_n` is the `n`-th part, and `go7_n` says
that it passes the check at its place in the tree. The trees were found by a search outside Lean.
-/

namespace Shepp.Small.Fast

def part7_12 : Tree :=
  .node 5 2 1 2 (.node 0 2 1 2 (.node 3 1 1 1 .leaf (.node 6 3 1 1 .leaf .leaf)) (.node 0 3 1 1
  (.node 1 3 1 1 (.node 0 5 1 1 (.node 6 3 1 1 .leaf .leaf) (.node 0 4 1 1 (.node 6 3 1 1 .leaf
  .leaf) (.node 6 1 5 4 .leaf .leaf))) (.node 0 5 1 1 .leaf .leaf)) (.node 1 3 1 1 .leaf (.node 0 5
  1 1 .leaf (.node 0 4 1 1 .leaf .leaf))))) (.node 5 1 1 1 (.node 0 3 1 1 (.node 0 2 1 1 (.node 1 3
  1 1 (.node 5 3 3 4 (.node 6 1 5 4 .leaf .leaf) .leaf) .leaf) (.node 3 1 1 1 .leaf (.node 0 4 1 1
  (.node 3 5 4 3 .leaf (.node 6 1 5 4 .leaf .leaf)) (.node 3 5 4 3 .leaf (.node 6 1 5 4 .leaf
  .leaf))))) (.node 0 2 1 1 (.node 3 2 1 1 .leaf .leaf) (.node 0 4 1 1 .leaf .leaf))) (.node 5 0 1 1
  (.node 0 3 1 1 (.node 5 3 1 1 (.node 1 3 1 1 (.node 6 3 1 1 (.node 2 3 1 2 (.node 4 3 1 1 (.node 0
  1 1 1 (.node 5 1 1 1 (.node 1 3 1 1 (.node 5 3 1 1 (.node 0 2 1 1 (.node 5 2 1 1 .leaf (.node 5 4
  1 1 .leaf .leaf)) (.node 6 4 1 1 .leaf .leaf)) (.node 6 4 1 1 .leaf .leaf)) (.node 0 2 1 1 (.node
  5 2 1 1 .leaf .leaf) .leaf)) (.node 4 5 1 1 .leaf .leaf)) (.node 0 2 1 1 .leaf .leaf)) (.node 0 2
  1 1 .leaf .leaf)) .leaf) (.node 0 2 1 1 .leaf .leaf)) (.node 0 2 1 1 (.node 5 2 1 1 .leaf .leaf)
  .leaf)) (.node 5 4 1 1 (.node 6 3 1 1 (.node 0 2 1 1 .leaf .leaf) (.node 0 4 3 4 .leaf .leaf))
  (.node 5 2 1 1 (.node 0 2 1 1 .leaf .leaf) .leaf))) (.node 2 5 1 1 (.node 0 4 1 1 (.node 5 4 1 1
  .leaf .leaf) .leaf) (.node 0 2 1 1 .leaf (.node 0 4 1 1 .leaf .leaf)))) (.node 0 2 1 1 (.node 2 5
  1 1 (.node 3 5 1 1 (.node 6 5 1 1 (.node 0 5 1 1 (.node 4 5 1 2 (.node 5 1 2 1 (.node 3 1 1 1
  .leaf (.node 3 5 5 3 .leaf .leaf)) (.node 0 5 1 5 (.node 6 5 1 2 (.node 5 2 4 1 .leaf (.node 5 3 2
  1 (.node 3 1 5 3 .leaf .leaf) (.node 5 4 3 1 .leaf (.node 5 1 3 1 .leaf (.node 5 0 13 2 .leaf
  (.node 5 3 2 1 .leaf (.node 5 6 3 1 .leaf (.node 6 1 1 1 .leaf .leaf)))))))) (.node 3 6 1 1 .leaf
  .leaf)) (.node 0 3 5 12 .leaf .leaf))) (.node 1 3 1 1 (.node 6 4 1 1 (.node 0 4 3 7 .leaf .leaf)
  .leaf) .leaf)) (.node 4 1 1 1 .leaf .leaf)) (.node 6 3 1 1 (.node 4 1 1 1 .leaf .leaf) .leaf))
  (.node 1 3 1 1 (.node 6 5 1 1 .leaf .leaf) (.node 6 5 1 1 .leaf .leaf))) .leaf) (.node 0 3 1 1
  (.node 3 5 1 1 (.node 0 4 1 1 (.node 6 5 1 1 (.node 0 5 1 1 (.node 2 5 1 1 (.node 4 5 1 2 (.node 0
  5 1 1 (.node 0 5 1 1 (.node 5 1 2 1 (.node 3 1 1 1 .leaf (.node 3 5 5 3 .leaf .leaf)) (.node 5 2 2
  1 .leaf (.node 5 6 1 1 .leaf (.node 5 3 2 1 (.node 1 3 3 5 .leaf .leaf) (.node 1 3 1 1 (.node 6 3
  1 1 (.node 5 0 3 1 .leaf (.node 2 3 1 3 (.node 4 5 1 3 (.node 0 5 1 7 (.node 5 2 11 1 .leaf (.node
  5 1 4 1 .leaf (.node 5 6 4 1 .leaf (.node 3 5 1 2 .leaf .leaf)))) .leaf) .leaf) .leaf)) .leaf)
  .leaf))))) (.node 3 1 1 1 .leaf .leaf)) (.node 3 1 1 1 .leaf .leaf)) (.node 1 3 1 1 (.node 4 3 1 1
  .leaf .leaf) .leaf)) (.node 1 4 1 1 .leaf .leaf)) (.node 1 4 1 1 .leaf .leaf)) (.node 3 6 1 1
  .leaf (.node 1 3 1 1 .leaf .leaf))) (.node 6 5 1 1 (.node 2 5 1 1 (.node 0 5 1 1 (.node 4 5 1 1
  (.node 4 5 1 1 (.node 4 5 1 1 (.node 5 1 2 1 (.node 3 1 1 1 .leaf (.node 3 5 5 3 .leaf .leaf))
  (.node 5 2 2 1 .leaf (.node 5 6 1 1 .leaf (.node 5 0 3 1 .leaf (.node 5 3 2 1 (.node 1 3 4 7 .leaf
  .leaf) (.node 5 4 6 1 .leaf (.node 1 3 1 1 (.node 6 3 1 1 (.node 2 3 1 3 (.node 5 0 5 1 .leaf
  (.node 5 2 11 1 .leaf (.node 5 6 4 1 .leaf (.node 5 1 4 1 .leaf (.node 5 4 7 1 .leaf (.node 5 3 2
  1 .leaf .leaf)))))) .leaf) .leaf) .leaf))))))) (.node 3 1 1 1 .leaf .leaf)) (.node 3 1 1 1 .leaf
  .leaf)) .leaf) .leaf) .leaf) (.node 3 6 1 1 .leaf .leaf))) (.node 0 4 1 1 (.node 1 3 1 1 (.node 5
  6 1 1 .leaf .leaf) (.node 5 6 1 1 .leaf .leaf)) (.node 3 1 4 3 .leaf (.node 5 6 1 1 .leaf
  .leaf)))) (.node 0 4 1 1 (.node 6 5 1 1 (.node 4 5 1 2 (.node 5 1 2 1 (.node 3 4 1 1 .leaf .leaf)
  (.node 5 3 3 1 .leaf (.node 3 4 1 1 (.node 5 0 4 1 .leaf (.node 5 2 5 1 .leaf (.node 5 6 2 1 .leaf
  .leaf))) (.node 0 1 1 1 (.node 5 2 5 1 .leaf (.node 6 5 1 2 .leaf .leaf)) .leaf)))) (.node 3 4 1 1
  .leaf .leaf)) .leaf) (.node 6 5 1 2 (.node 5 1 2 1 .leaf (.node 0 1 1 1 (.node 3 1 1 1 (.node 4 1
  1 1 (.node 5 2 19 4 .leaf (.node 5 4 6 1 .leaf .leaf)) .leaf) .leaf) .leaf)) .leaf))))))

set_option maxRecDepth 100000 in
theorem go7_12 :
    goR 16 323904 224 360 wt7 31680 part7_12 (cutL 4 2 1 1 4 (cutL 6 2 1 1 6 (cutL 6 0 1 1 0
    root7))) = true := by
  decide +kernel

def part7_13 : Tree :=
  .node 0 1 1 1 (.node 6 4 1 1 (.node 1 4 1 1 (.node 3 4 1 1 .leaf (.node 5 3 3 4 .leaf .leaf))
  (.node 1 2 1 1 (.node 5 3 3 4 .leaf .leaf) (.node 1 3 1 1 .leaf .leaf))) (.node 1 3 1 1 (.node 6 0
  1 1 (.node 3 5 4 3 .leaf (.node 2 1 1 1 .leaf (.node 0 3 1 3 .leaf .leaf))) (.node 5 3 1 1 (.node
  6 3 1 1 (.node 2 3 1 1 (.node 6 1 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 0 3 2 7 .leaf .leaf))
  .leaf) .leaf) .leaf)) (.node 6 0 1 1 .leaf .leaf))) (.node 6 4 1 1 (.node 0 5 1 1 (.node 3 4 1 1
  .leaf (.node 3 0 1 1 .leaf (.node 5 3 3 4 .leaf .leaf))) (.node 2 3 1 1 (.node 0 2 1 1 (.node 4 2
  1 1 (.node 1 3 1 3 .leaf .leaf) .leaf) .leaf) .leaf)) (.node 0 5 1 1 (.node 5 3 1 1 (.node 3 6 1 1
  .leaf (.node 3 0 1 1 .leaf (.node 6 1 1 1 .leaf (.node 6 0 1 1 .leaf .leaf)))) (.node 6 5 1 1
  .leaf .leaf)) (.node 0 3 1 1 (.node 3 5 1 1 (.node 6 1 12 5 .leaf .leaf) (.node 3 6 1 1 .leaf
  (.node 3 1 3 1 .leaf (.node 2 3 1 1 (.node 6 0 1 1 .leaf (.node 6 5 1 1 .leaf (.node 6 1 1 1 .leaf
  .leaf))) .leaf)))) (.node 6 0 2 1 .leaf (.node 6 1 12 5 .leaf .leaf)))))

set_option maxRecDepth 100000 in
theorem go7_13 :
    goR 16 323904 224 360 wt7 31680 part7_13 (cutL 5 1 1 1 5 (cutL 4 1 2 1 4 (cutL 0 4 1 2 0 (cutL 4
    2 1 1 2 (cutL 6 2 1 1 6 (cutL 6 0 1 1 0 root7)))))) = true := by
  decide +kernel

def part7_14 : Tree :=
  .node 3 5 1 1 (.node 5 2 2 1 (.node 0 1 1 1 (.node 1 3 1 1 (.node 3 4 1 1 .leaf (.node 3 0 7 3
  .leaf .leaf)) .leaf) (.node 2 3 1 1 (.node 3 0 5 3 .leaf (.node 3 4 3 2 .leaf .leaf)) .leaf))
  (.node 0 5 1 2 (.node 4 5 1 3 (.node 6 5 1 3 (.node 5 1 2 1 (.node 1 2 1 1 (.node 5 2 1 1 (.node 0
  3 1 2 .leaf .leaf) .leaf) (.node 0 1 1 1 .leaf .leaf)) (.node 5 6 2 1 (.node 0 1 1 1 .leaf .leaf)
  (.node 5 0 2 1 (.node 1 2 1 1 (.node 0 1 1 1 (.node 5 1 1 1 .leaf .leaf) .leaf) .leaf) (.node 5 3
  2 1 (.node 0 1 1 1 (.node 1 4 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf) (.node 0 3 4 11 (.node 1 3 1
  4 .leaf .leaf) .leaf)) (.node 0 1 1 1 (.node 5 2 3 1 (.node 1 2 1 1 .leaf .leaf) (.node 5 4 4 1
  .leaf (.node 5 6 6 1 .leaf (.node 5 1 3 1 (.node 1 3 1 1 .leaf .leaf) (.node 3 4 1 1 (.node 5 0 7
  1 .leaf .leaf) (.node 5 0 7 1 .leaf (.node 3 5 1 2 (.node 5 2 4 1 .leaf .leaf) .leaf))))))) (.node
  2 5 1 3 (.node 5 4 4 1 .leaf (.node 5 6 6 1 .leaf (.node 5 0 9 2 .leaf (.node 1 5 1 7 (.node 5 3 2
  1 .leaf (.node 5 2 4 1 .leaf (.node 0 2 1 1 (.node 5 4 5 1 .leaf (.node 5 6 7 1 .leaf (.node 5 1 7
  1 .leaf (.node 5 0 13 1 .leaf (.node 5 3 3 1 .leaf (.node 5 4 5 1 .leaf (.node 5 6 8 1 .leaf
  (.node 5 2 4 1 .leaf (.node 5 1 9 1 .leaf .leaf))))))))) .leaf))) .leaf)))) .leaf)))))) (.node 0 1
  1 1 (.node 1 3 1 1 .leaf .leaf) .leaf)) (.node 0 1 1 1 (.node 1 2 1 1 (.node 3 4 3 2 .leaf .leaf)
  .leaf) (.node 3 4 3 2 .leaf .leaf))) (.node 3 1 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 0 3 1 1
  (.node 5 3 1 1 (.node 4 3 1 1 .leaf .leaf) .leaf) .leaf)))) (.node 0 1 1 1 (.node 1 2 1 1 (.node 3
  4 1 1 (.node 5 4 1 1 .leaf .leaf) (.node 3 0 3 1 .leaf (.node 2 5 1 1 .leaf .leaf))) (.node 3 4 1
  1 .leaf (.node 3 1 4 3 .leaf .leaf))) (.node 0 2 1 1 (.node 4 2 1 1 (.node 1 2 1 2 (.node 2 3 1 1
  (.node 4 3 1 2 (.node 3 0 1 1 .leaf (.node 3 1 1 1 .leaf .leaf)) .leaf) .leaf) (.node 1 3 1 3
  .leaf .leaf)) (.node 1 3 1 3 .leaf .leaf)) (.node 0 3 1 2 (.node 1 3 1 3 .leaf .leaf) .leaf)))

set_option maxRecDepth 100000 in
theorem go7_14 :
    goR 16 323904 224 360 wt7 31680 part7_14 (cutL 6 4 1 1 6 (cutL 5 1 1 1 1 (cutL 4 1 2 1 4 (cutL 0
    4 1 2 0 (cutL 4 2 1 1 2 (cutL 6 2 1 1 6 (cutL 6 0 1 1 0 root7))))))) = true := by
  decide +kernel

def part7_15 : Tree :=
  .node 6 0 1 1 (.node 3 5 1 1 (.node 5 2 2 1 (.node 0 1 1 1 (.node 6 1 1 1 (.node 1 3 1 1 (.node 3
  2 1 1 .leaf .leaf) .leaf) (.node 2 3 1 1 .leaf .leaf)) (.node 3 0 1 1 .leaf (.node 2 3 1 1 .leaf
  .leaf))) (.node 5 0 1 1 (.node 1 3 1 1 (.node 0 2 1 1 (.node 6 3 1 2 (.node 3 4 2 1 .leaf (.node 5
  1 1 1 .leaf .leaf)) .leaf) .leaf) (.node 1 2 3 2 .leaf .leaf)) (.node 5 4 2 1 (.node 0 1 1 1
  (.node 6 1 1 1 .leaf .leaf) .leaf) (.node 5 6 2 1 (.node 1 2 1 1 (.node 0 1 1 1 .leaf .leaf)
  (.node 1 3 1 1 .leaf .leaf)) (.node 5 4 1 1 (.node 1 3 1 1 .leaf .leaf) (.node 0 5 1 1 (.node 5 1
  2 1 (.node 1 2 1 1 (.node 5 2 1 1 (.node 3 0 2 1 .leaf .leaf) .leaf) (.node 1 3 1 1 (.node 5 3 4 7
  .leaf .leaf) .leaf)) (.node 5 4 1 1 (.node 1 2 1 1 (.node 0 1 1 1 .leaf .leaf) .leaf) (.node 6 5 1
  5 (.node 0 5 1 4 (.node 5 3 2 1 (.node 0 1 1 1 (.node 6 1 1 1 (.node 3 1 5 3 .leaf .leaf) .leaf)
  (.node 0 3 2 7 .leaf .leaf)) (.node 5 2 3 1 (.node 0 1 1 1 (.node 6 1 1 1 .leaf .leaf) .leaf)
  (.node 0 1 1 1 (.node 1 3 1 1 (.node 5 4 11 2 .leaf (.node 6 1 1 1 (.node 5 3 2 1 .leaf (.node 5 1
  4 1 .leaf (.node 0 3 1 2 (.node 5 6 10 1 .leaf (.node 5 4 13 1 .leaf .leaf)) .leaf))) (.node 6 5 1
  6 (.node 5 3 2 1 .leaf (.node 0 3 1 2 (.node 5 1 10 1 .leaf (.node 5 4 13 1 .leaf .leaf)) .leaf))
  .leaf))) (.node 6 1 1 1 .leaf .leaf)) (.node 5 4 11 2 .leaf (.node 0 3 1 1 (.node 6 5 1 6 (.node 5
  1 7 1 .leaf (.node 5 3 2 1 .leaf (.node 5 0 6 1 .leaf (.node 5 4 13 1 .leaf .leaf)))) .leaf)
  (.node 6 5 1 6 .leaf .leaf)))))) (.node 1 3 1 1 (.node 0 2 1 1 (.node 5 2 1 1 (.node 1 2 1 1 .leaf
  .leaf) .leaf) .leaf) .leaf)) (.node 0 1 1 1 (.node 1 2 1 1 .leaf .leaf) .leaf)))) (.node 1 2 1 1
  .leaf .leaf))))))) (.node 0 1 1 1 (.node 6 1 1 1 (.node 1 2 1 1 (.node 0 3 1 3 (.node 3 6 4 1
  .leaf (.node 5 2 1 1 .leaf .leaf)) .leaf) (.node 1 3 3 4 .leaf .leaf)) (.node 0 3 1 3 (.node 2 5 1
  1 .leaf .leaf) .leaf)) (.node 0 3 1 1 (.node 1 3 1 3 (.node 2 3 1 1 (.node 5 6 2 1 .leaf (.node 4
  5 1 2 .leaf .leaf)) .leaf) .leaf) (.node 2 5 1 1 .leaf .leaf)))) (.node 3 5 1 1 (.node 6 5 1 1
  (.node 0 1 1 1 (.node 2 5 1 2 (.node 5 4 2 1 (.node 3 1 1 1 .leaf .leaf) (.node 5 0 2 1 (.node 3 1
  1 1 .leaf .leaf) (.node 4 5 1 2 (.node 5 1 2 1 (.node 3 1 1 1 .leaf (.node 5 3 3 5 .leaf .leaf))
  (.node 5 6 1 1 .leaf (.node 5 0 7 1 .leaf (.node 3 5 1 2 (.node 1 3 1 1 (.node 6 3 1 1 (.node 5 2
  3 1 .leaf (.node 5 4 11 2 .leaf (.node 5 0 9 1 .leaf (.node 5 1 4 1 .leaf (.node 5 6 4 1 .leaf
  (.node 5 3 2 1 .leaf (.node 5 4 13 1 .leaf .leaf))))))) .leaf) .leaf) (.node 3 1 5 3 .leaf
  .leaf))))) .leaf))) (.node 1 3 1 1 (.node 2 3 1 1 (.node 6 4 7 4 .leaf .leaf) .leaf) .leaf))
  (.node 5 2 2 1 (.node 6 2 1 1 .leaf .leaf) (.node 4 5 1 4 (.node 0 5 1 4 (.node 5 1 6 1 .leaf
  (.node 5 6 2 1 .leaf (.node 3 5 1 2 (.node 5 2 3 1 .leaf (.node 5 4 17 3 .leaf (.node 5 0 6 1
  .leaf (.node 5 1 8 1 .leaf (.node 5 3 2 1 .leaf (.node 5 6 3 1 .leaf (.node 0 4 3 1 (.node 5 2 4 1
  .leaf (.node 5 4 19 1 .leaf .leaf)) .leaf))))))) .leaf))) .leaf) .leaf))) (.node 0 1 1 1 (.node 3
  6 1 1 .leaf (.node 1 3 1 1 .leaf .leaf)) (.node 6 3 1 1 .leaf .leaf))) (.node 0 1 1 1 (.node 1 3 1
  1 (.node 5 6 1 1 (.node 3 6 1 1 .leaf .leaf) (.node 2 3 1 1 (.node 0 3 1 4 (.node 4 3 1 2 .leaf
  .leaf) .leaf) .leaf)) (.node 5 6 1 1 .leaf .leaf)) (.node 6 5 1 1 (.node 2 3 1 1 (.node 0 4 1 1
  (.node 1 2 1 1 (.node 0 3 1 5 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)))

set_option maxRecDepth 100000 in
theorem go7_15 :
    goR 16 323904 224 360 wt7 31680 part7_15 (cutL 6 4 1 1 4 (cutL 5 1 1 1 1 (cutL 4 1 2 1 4 (cutL 0
    4 1 2 0 (cutL 4 2 1 1 2 (cutL 6 2 1 1 6 (cutL 6 0 1 1 0 root7))))))) = true := by
  decide +kernel

def part7_16 : Tree :=
  .node 6 4 1 2 (.node 5 3 4 3 (.node 0 4 1 2 (.node 3 5 1 1 (.node 5 1 1 1 .leaf .leaf) (.node 2 3
  1 1 (.node 1 3 1 1 (.node 0 1 1 1 (.node 3 0 2 1 .leaf (.node 6 3 1 1 (.node 3 4 1 1 .leaf (.node
  3 0 1 1 .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf)) (.node 3 5 1 1 (.node 2 5 1 2 (.node 1 5 2 1
  .leaf .leaf) (.node 5 0 1 4 .leaf .leaf)) (.node 0 1 1 1 (.node 2 3 1 1 (.node 1 3 1 1 (.node 3 6
  2 1 .leaf (.node 3 0 3 1 .leaf (.node 4 3 1 3 .leaf .leaf))) .leaf) .leaf) .leaf))) (.node 0 4 1 2
  (.node 5 1 1 1 (.node 2 3 3 1 .leaf .leaf) (.node 5 0 1 1 (.node 2 3 3 1 .leaf .leaf) (.node 5 2 2
  1 (.node 2 3 3 1 .leaf .leaf) (.node 5 6 1 1 .leaf (.node 5 1 2 1 .leaf (.node 5 0 2 1 .leaf
  (.node 5 6 1 1 .leaf (.node 5 4 1 1 .leaf (.node 5 3 5 1 .leaf (.node 5 0 6 1 .leaf (.node 5 6 4 1
  .leaf (.node 2 5 1 3 (.node 5 1 4 1 .leaf (.node 6 3 3 1 (.node 0 3 3 1 (.node 1 3 3 1 (.node 2 3
  3 1 (.node 0 1 1 1 (.node 5 4 2 1 .leaf (.node 5 3 6 1 .leaf (.node 5 0 45 1 .leaf (.node 5 1 18 1
  .leaf (.node 5 2 15 1 .leaf (.node 6 5 1 18 (.node 5 4 2 1 .leaf (.node 5 3 9 1 .leaf (.node 5 0
  48 1 .leaf (.node 5 1 21 1 .leaf (.node 5 2 18 1 .leaf (.node 5 6 21 1 .leaf .leaf))))))
  .leaf)))))) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)))))))))))) (.node 5 1 1 1 (.node 2 3 1 2
  (.node 0 3 11 6 .leaf .leaf) .leaf) (.node 5 2 9 4 (.node 2 3 3 1 (.node 0 3 11 6 .leaf .leaf)
  .leaf) (.node 5 6 2 1 (.node 0 3 11 6 .leaf .leaf) (.node 5 0 1 1 (.node 0 3 11 6 .leaf .leaf)
  (.node 5 0 1 1 .leaf (.node 5 4 5 1 .leaf (.node 5 1 7 2 .leaf (.node 5 0 2 1 .leaf (.node 3 5 1 5
  (.node 6 5 1 4 (.node 5 2 11 1 .leaf (.node 0 1 2 1 (.node 5 4 13 2 .leaf (.node 5 0 17 1 .leaf
  (.node 5 1 9 1 .leaf (.node 3 5 1 6 (.node 5 6 5 1 .leaf (.node 5 2 16 1 .leaf (.node 5 4 15 1
  .leaf (.node 5 0 18 1 .leaf (.node 5 1 12 1 .leaf .leaf))))) .leaf)))) .leaf)) .leaf) (.node 3 0 1
  1 .leaf (.node 4 3 11 15 .leaf .leaf))))))))))))) (.node 6 1 1 1 (.node 3 5 1 1 (.node 2 5 1 2
  (.node 5 1 1 1 .leaf (.node 5 0 1 1 .leaf (.node 5 6 1 1 .leaf (.node 5 4 13 4 .leaf (.node 5 0 1
  1 .leaf (.node 5 6 19 4 .leaf (.node 5 1 7 2 .leaf (.node 5 0 2 1 .leaf (.node 5 3 2 1 (.node 0 3
  4 11 .leaf .leaf) (.node 5 2 3 1 .leaf (.node 5 4 15 1 .leaf (.node 5 0 9 2 .leaf (.node 5 6 23 1
  .leaf (.node 5 1 9 1 .leaf (.node 5 3 2 1 .leaf (.node 5 2 4 1 .leaf (.node 0 5 1 9 (.node 5 6 26
  1 .leaf (.node 5 4 20 1 .leaf (.node 5 1 12 1 .leaf (.node 5 3 3 1 .leaf (.node 5 0 12 1 .leaf
  (.node 5 6 32 1 .leaf .leaf)))))) .leaf))))))))))))))))) (.node 2 3 1 1 (.node 0 3 5 8 .leaf
  .leaf) .leaf)) (.node 0 3 1 1 (.node 1 3 1 1 (.node 3 4 1 1 .leaf (.node 2 5 1 1 .leaf .leaf))
  .leaf) (.node 0 5 5 8 .leaf .leaf))) (.node 3 5 1 1 (.node 6 0 1 1 (.node 5 2 2 1 (.node 2 3 1 1
  .leaf .leaf) (.node 5 1 1 1 .leaf (.node 0 5 1 2 (.node 5 6 2 1 .leaf (.node 5 4 3 1 .leaf (.node
  5 1 14 3 .leaf (.node 5 6 5 1 .leaf (.node 5 0 4 1 .leaf (.node 5 3 2 1 (.node 3 0 7 2 .leaf
  (.node 3 6 4 1 .leaf .leaf)) (.node 5 2 3 1 .leaf (.node 5 4 4 1 .leaf (.node 5 1 35 2 .leaf
  (.node 5 6 13 2 .leaf (.node 5 0 9 2 .leaf (.node 5 3 2 1 .leaf (.node 5 2 4 1 .leaf (.node 5 1 39
  1 .leaf (.node 5 4 5 1 .leaf (.node 5 6 15 1 .leaf (.node 5 0 9 1 .leaf (.node 5 3 3 1 .leaf
  (.node 5 1 48 1 .leaf .leaf))))))))))))))))))) .leaf))) (.node 2 5 1 2 (.node 6 5 1 1 (.node 5 1 1
  1 (.node 3 0 2 1 .leaf .leaf) (.node 5 0 2 1 .leaf (.node 5 6 1 1 .leaf (.node 5 4 3 1 .leaf
  (.node 5 1 14 3 .leaf (.node 5 0 5 1 .leaf (.node 5 3 2 1 (.node 3 4 1 1 .leaf .leaf) (.node 5 2 3
  1 .leaf (.node 5 6 5 2 .leaf (.node 3 4 1 1 (.node 5 4 4 1 .leaf (.node 5 1 35 2 .leaf (.node 5 3
  6 1 .leaf .leaf))) (.node 5 1 35 2 .leaf (.node 5 0 13 2 .leaf (.node 6 3 1 2 (.node 5 4 6 1 .leaf
  (.node 5 3 2 1 .leaf (.node 5 2 4 1 .leaf .leaf))) .leaf))))))))))))) (.node 3 6 1 1 .leaf (.node
  3 0 2 1 .leaf .leaf))) (.node 3 6 1 1 .leaf (.node 3 4 1 1 .leaf .leaf)))) (.node 6 0 1 1 (.node 0
  1 1 1 (.node 6 1 1 1 (.node 2 3 1 1 (.node 4 3 1 2 (.node 0 3 1 1 .leaf .leaf) .leaf) .leaf)
  .leaf) .leaf) (.node 6 4 1 1 (.node 3 4 1 1 .leaf (.node 0 3 1 3 .leaf .leaf)) (.node 5 6 1 1
  .leaf (.node 0 3 1 3 .leaf .leaf))))))

set_option maxRecDepth 100000 in
theorem go7_16 :
    goR 16 323904 224 360 wt7 31680 part7_16 (cutL 4 1 2 1 1 (cutL 0 4 1 2 0 (cutL 4 2 1 1 2 (cutL 6
    2 1 1 6 (cutL 6 0 1 1 0 root7))))) = true := by
  decide +kernel

def part7_17 : Tree :=
  .node 5 1 1 1 (.node 0 3 1 1 (.node 1 3 1 1 (.node 6 4 1 1 (.node 0 2 1 1 (.node 3 5 4 3 .leaf
  (.node 2 1 1 1 .leaf (.node 4 3 1 3 .leaf .leaf))) .leaf) (.node 3 4 1 1 .leaf (.node 0 2 1 1
  (.node 3 5 4 3 .leaf (.node 6 1 5 4 .leaf .leaf)) (.node 5 3 3 4 (.node 6 1 5 4 .leaf .leaf)
  .leaf)))) (.node 0 2 1 1 (.node 6 4 1 1 .leaf .leaf) (.node 6 4 1 1 .leaf .leaf))) (.node 0 2 1 1
  (.node 3 2 1 1 (.node 6 4 1 1 .leaf .leaf) .leaf) (.node 6 4 1 1 .leaf .leaf))) (.node 0 2 1 1
  (.node 5 0 1 1 (.node 6 4 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 1 3 3 4 (.node 3 6 1 1 .leaf
  (.node 2 1 3 1 .leaf .leaf)) .leaf)) (.node 5 4 1 1 (.node 1 3 1 1 (.node 3 6 1 1 .leaf (.node 3 5
  1 1 (.node 4 6 3 5 .leaf .leaf) (.node 6 4 1 1 .leaf (.node 6 5 1 1 .leaf (.node 0 3 2 5 .leaf
  .leaf))))) (.node 6 1 1 1 .leaf .leaf)) (.node 6 4 1 1 (.node 3 5 1 1 (.node 2 5 1 2 (.node 5 0 1
  1 .leaf (.node 5 6 2 1 .leaf (.node 4 5 1 2 (.node 5 0 1 1 .leaf (.node 1 5 1 2 (.node 5 6 7 1
  .leaf (.node 5 3 2 1 (.node 1 2 1 1 .leaf .leaf) (.node 5 4 17 3 .leaf (.node 5 0 5 1 .leaf (.node
  5 2 3 1 .leaf (.node 1 5 1 3 (.node 5 6 9 1 .leaf (.node 5 4 19 1 .leaf (.node 5 3 2 1 .leaf
  (.node 5 0 11 2 .leaf (.node 5 2 4 1 .leaf .leaf))))) .leaf)))))) (.node 1 3 1 1 .leaf .leaf)))
  .leaf))) (.node 2 1 1 1 .leaf (.node 3 2 1 1 .leaf .leaf))) (.node 1 2 1 1 (.node 4 3 1 3 (.node 5
  2 1 1 .leaf (.node 3 0 5 2 .leaf .leaf)) .leaf) (.node 1 3 3 4 .leaf .leaf))) (.node 3 5 1 1
  (.node 6 5 1 1 (.node 2 5 1 2 (.node 0 5 1 1 (.node 4 5 1 2 (.node 5 0 1 1 (.node 3 1 1 1 .leaf
  .leaf) (.node 4 5 1 2 (.node 5 1 2 1 (.node 3 1 1 1 .leaf (.node 3 6 1 1 .leaf .leaf)) (.node 5 6
  1 1 .leaf (.node 3 5 1 2 (.node 1 3 1 1 (.node 6 3 1 1 (.node 0 5 1 5 (.node 5 4 23 3 .leaf (.node
  5 2 3 1 .leaf (.node 5 6 4 1 .leaf (.node 5 3 2 1 .leaf (.node 5 1 4 1 .leaf (.node 5 4 25 1 .leaf
  (.node 5 0 11 2 .leaf .leaf))))))) .leaf) .leaf) .leaf) (.node 3 1 5 3 .leaf .leaf)))) (.node 3 1
  1 1 .leaf .leaf))) (.node 3 1 1 1 .leaf .leaf)) (.node 3 1 1 1 .leaf .leaf)) (.node 1 3 1 1 (.node
  2 3 1 1 .leaf .leaf) .leaf)) (.node 3 6 1 1 .leaf (.node 2 1 1 1 .leaf .leaf))) (.node 0 1 1 1
  (.node 5 6 1 1 (.node 3 1 4 3 .leaf (.node 3 6 1 1 .leaf (.node 0 3 3 11 .leaf .leaf))) (.node 3 1
  4 3 .leaf (.node 2 5 1 1 (.node 0 3 3 11 .leaf .leaf) .leaf))) .leaf))))) (.node 0 3 1 1 (.node 5
  0 1 1 (.node 6 4 1 1 .leaf (.node 3 4 1 1 .leaf (.node 1 3 3 4 .leaf .leaf))) (.node 5 2 1 1
  (.node 6 4 1 1 .leaf (.node 1 6 1 1 (.node 3 6 1 1 .leaf (.node 1 3 1 2 .leaf .leaf)) .leaf))
  (.node 5 4 1 1 (.node 1 3 1 1 (.node 6 3 1 1 (.node 3 5 1 1 .leaf (.node 6 4 1 1 .leaf (.node 6 5
  1 1 .leaf .leaf))) .leaf) .leaf) (.node 6 4 1 1 (.node 3 5 1 1 (.node 5 1 2 1 .leaf (.node 0 5 1 1
  (.node 5 4 5 1 .leaf (.node 6 5 1 6 (.node 5 2 4 1 .leaf (.node 5 0 7 2 .leaf (.node 5 3 2 1 .leaf
  (.node 5 1 3 1 .leaf .leaf)))) .leaf)) .leaf)) (.node 1 3 3 4 .leaf .leaf)) (.node 3 5 1 1 (.node
  6 5 1 1 (.node 0 5 1 1 (.node 2 5 1 1 (.node 4 5 1 2 (.node 5 2 1 1 (.node 3 1 1 1 .leaf .leaf)
  (.node 5 1 2 1 (.node 1 6 1 1 (.node 5 3 3 5 .leaf .leaf) .leaf) (.node 5 0 2 1 .leaf (.node 5 6 1
  1 .leaf (.node 5 4 7 1 .leaf (.node 3 5 1 2 (.node 5 2 5 1 .leaf (.node 6 5 1 2 (.node 1 6 1 1
  (.node 5 0 4 1 .leaf (.node 5 4 9 1 .leaf (.node 3 5 1 2 (.node 6 3 1 1 (.node 1 3 1 2 (.node 5 2
  6 1 .leaf .leaf) .leaf) .leaf) .leaf))) .leaf) .leaf)) (.node 1 3 3 5 .leaf .leaf))))))) (.node 3
  1 1 1 .leaf .leaf)) (.node 3 1 1 1 .leaf .leaf)) .leaf) (.node 6 3 1 1 .leaf .leaf)) (.node 1 6 1
  1 (.node 6 5 1 1 (.node 1 3 1 2 (.node 0 6 1 1 .leaf .leaf) .leaf) (.node 3 6 1 1 .leaf .leaf))
  .leaf)))))) (.node 5 0 1 1 .leaf (.node 6 4 1 1 (.node 3 5 2 5 (.node 5 0 1 1 .leaf (.node 5 2 7 2
  .leaf (.node 5 4 4 1 .leaf (.node 5 6 16 3 .leaf .leaf)))) .leaf) (.node 6 5 1 1 (.node 5 3 1 1
  .leaf (.node 5 2 1 1 .leaf (.node 5 4 1 1 .leaf (.node 5 1 2 1 .leaf (.node 0 1 1 1 (.node 3 5 1 3
  (.node 5 2 2 1 .leaf (.node 5 4 6 1 .leaf (.node 5 6 2 1 .leaf .leaf))) .leaf) .leaf)))))
  .leaf)))))

set_option maxRecDepth 100000 in
theorem go7_17 :
    goR 16 323904 224 360 wt7 31680 part7_17 (cutL 4 1 1 1 4 (cutL 0 4 1 2 4 (cutL 4 2 1 1 2 (cutL 6
    2 1 1 6 (cutL 6 0 1 1 0 root7))))) = true := by
  decide +kernel

def part7_18 : Tree :=
  .node 0 2 1 1 (.node 5 0 1 1 (.node 6 4 1 1 .leaf (.node 6 1 1 1 .leaf .leaf)) (.node 5 1 1 1
  (.node 6 4 1 1 .leaf (.node 3 5 1 1 .leaf (.node 3 6 1 1 .leaf .leaf))) (.node 3 5 1 1 (.node 6 5
  1 1 (.node 5 2 2 1 (.node 2 3 1 1 (.node 6 4 1 1 .leaf .leaf) .leaf) (.node 5 4 1 1 (.node 6 4 4 3
  .leaf .leaf) (.node 5 1 1 1 .leaf (.node 5 0 2 1 .leaf (.node 5 6 2 1 (.node 3 6 1 1 .leaf .leaf)
  (.node 5 1 2 1 .leaf (.node 5 4 7 2 .leaf (.node 5 3 2 1 (.node 6 3 1 2 .leaf .leaf) (.node 5 2 3
  1 .leaf (.node 4 3 1 2 (.node 6 1 1 1 .leaf (.node 6 4 2 1 .leaf .leaf)) (.node 6 4 2 1 .leaf
  .leaf))))))))))) (.node 3 4 1 1 .leaf (.node 3 6 1 1 .leaf (.node 5 2 1 1 .leaf .leaf)))) (.node 6
  4 1 1 (.node 4 3 1 2 .leaf .leaf) (.node 6 1 1 1 .leaf .leaf))))) (.node 0 3 1 1 (.node 5 0 1 1
  (.node 6 4 1 1 .leaf (.node 6 1 1 1 .leaf .leaf)) (.node 5 2 1 1 (.node 6 4 1 1 .leaf (.node 6 1 1
  1 .leaf .leaf)) (.node 5 1 1 1 (.node 6 4 1 1 .leaf (.node 3 5 1 1 .leaf (.node 3 6 1 1 .leaf
  .leaf))) (.node 6 4 1 1 (.node 5 3 4 3 .leaf .leaf) (.node 6 1 1 1 (.node 5 3 4 3 .leaf (.node 5 4
  9 2 .leaf (.node 0 6 1 1 (.node 5 1 5 1 .leaf .leaf) .leaf))) (.node 3 5 1 1 (.node 5 6 2 1 .leaf
  (.node 5 0 2 1 .leaf (.node 4 5 2 9 (.node 5 1 6 1 .leaf (.node 5 2 4 1 .leaf (.node 5 3 2 1 .leaf
  .leaf))) .leaf))) .leaf)))))) (.node 6 4 1 1 .leaf (.node 6 1 1 1 (.node 5 0 9 5 .leaf .leaf)
  (.node 5 0 9 5 .leaf (.node 6 5 1 1 (.node 5 3 5 2 .leaf (.node 5 2 17 5 .leaf (.node 5 1 1 1
  .leaf .leaf))) .leaf)))))

set_option maxRecDepth 100000 in
theorem go7_18 :
    goR 16 323904 224 360 wt7 31680 part7_18 (cutL 4 1 1 1 1 (cutL 0 4 1 2 4 (cutL 4 2 1 1 2 (cutL 6
    2 1 1 6 (cutL 6 0 1 1 0 root7))))) = true := by
  decide +kernel

def part7_19 : Tree :=
  .node 5 3 4 3 (.node 0 4 1 2 (.node 3 5 1 1 (.node 1 6 1 2 .leaf .leaf) (.node 1 2 1 1 (.node 0 2
  1 1 (.node 6 3 1 1 (.node 3 1 1 1 .leaf (.node 2 3 1 1 (.node 1 3 1 1 (.node 0 3 1 4 (.node 3 4 1
  1 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf)) (.node 3 5 1 1 (.node 6 5 1 1 (.node 1
  5 2 1 .leaf .leaf) (.node 1 6 1 2 .leaf .leaf)) (.node 1 2 1 1 (.node 0 2 1 1 (.node 3 6 2 1 .leaf
  (.node 4 2 1 1 (.node 0 1 1 1 (.node 3 2 2 1 .leaf (.node 3 1 3 1 .leaf (.node 3 4 6 1 .leaf
  (.node 0 5 8 11 .leaf .leaf)))) .leaf) .leaf)) .leaf) .leaf))) (.node 5 1 1 1 (.node 0 4 1 2
  (.node 3 1 1 7 .leaf .leaf) (.node 0 3 1 2 (.node 1 6 1 2 .leaf .leaf) .leaf)) (.node 5 0 2 1
  (.node 0 3 3 1 (.node 3 4 1 3 .leaf (.node 3 6 1 3 .leaf (.node 5 1 1 1 (.node 0 4 1 2 .leaf
  .leaf) .leaf))) .leaf) (.node 5 4 1 1 (.node 0 4 1 2 .leaf (.node 0 5 1 2 .leaf (.node 3 6 3 13
  .leaf .leaf))) (.node 5 2 1 1 (.node 0 4 1 2 .leaf (.node 3 6 3 13 .leaf .leaf)) (.node 1 5 1 2
  (.node 5 6 1 1 (.node 0 4 1 2 (.node 6 3 13 3 .leaf .leaf) (.node 6 3 1 1 .leaf .leaf)) (.node 5 0
  1 1 (.node 3 4 1 3 .leaf (.node 3 6 2 5 .leaf (.node 0 4 3 2 .leaf .leaf))) (.node 2 5 1 1 (.node
  3 5 1 5 (.node 0 4 1 2 (.node 5 2 4 1 .leaf (.node 5 1 4 1 .leaf (.node 5 0 13 2 .leaf (.node 0 1
  1 2 (.node 1 2 1 1 (.node 0 2 1 4 (.node 5 4 2 1 (.node 3 6 1 5 .leaf .leaf) (.node 5 6 2 1 (.node
  3 6 1 3 .leaf (.node 5 3 3 1 .leaf .leaf)) (.node 5 3 6 1 (.node 6 3 3 1 .leaf .leaf) (.node 5 2 5
  1 .leaf (.node 5 1 9 1 .leaf (.node 5 0 41 1 .leaf (.node 5 3 9 1 .leaf (.node 6 5 1 1 .leaf
  (.node 3 6 1 18 .leaf .leaf))))))))) (.node 6 3 3 1 .leaf (.node 6 1 4 1 .leaf (.node 1 3 3 2
  (.node 0 3 3 4 (.node 2 3 3 8 (.node 6 0 24 1 .leaf (.node 6 2 36 1 .leaf (.node 6 0 12 1 .leaf
  (.node 5 4 2 1 .leaf (.node 5 6 2 1 .leaf .leaf))))) .leaf) .leaf) .leaf)))) (.node 5 6 2 1 .leaf
  .leaf)) .leaf)))) (.node 5 0 1 1 .leaf (.node 2 5 1 1 (.node 5 1 4 1 (.node 6 3 6 1 .leaf .leaf)
  (.node 5 2 4 1 (.node 6 3 6 1 .leaf .leaf) (.node 0 1 1 1 (.node 5 4 13 2 .leaf (.node 6 5 1 2
  (.node 1 2 1 1 (.node 0 2 1 2 (.node 3 5 1 6 (.node 5 0 17 1 .leaf (.node 2 3 3 1 (.node 5 1 9 1
  .leaf (.node 5 4 15 1 .leaf (.node 5 2 21 1 .leaf (.node 5 3 9 1 .leaf (.node 6 5 1 1 (.node 5 0
  19 1 .leaf .leaf) (.node 3 6 1 18 .leaf .leaf)))))) .leaf)) (.node 6 3 3 1 .leaf .leaf)) .leaf)
  .leaf) (.node 3 6 1 3 (.node 6 1 1 1 .leaf (.node 6 2 1 1 .leaf (.node 6 0 6 1 .leaf (.node 6 4 31
  3 .leaf .leaf)))) (.node 5 3 3 1 .leaf .leaf)))) (.node 0 2 1 1 (.node 5 4 13 2 .leaf (.node 6 5 1
  2 .leaf .leaf)) .leaf)))) .leaf))) (.node 0 4 1 2 (.node 3 6 2 5 .leaf .leaf) (.node 6 3 5 2
  (.node 0 3 10 9 .leaf .leaf) (.node 5 0 3 7 .leaf .leaf)))) (.node 0 4 1 2 .leaf (.node 6 3 5 2
  .leaf .leaf))))) (.node 0 4 1 2 .leaf .leaf))))))

set_option maxRecDepth 100000 in
theorem go7_19 :
    goR 16 323904 224 360 wt7 31680 part7_19 (cutL 2 4 1 2 2 (cutL 1 4 1 2 1 (cutL 0 4 1 2 0 (cutL 6
    4 1 1 6 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7)))))) = true := by
  decide +kernel

def part7_20 : Tree :=
  .node 2 1 1 1 (.node 3 5 1 1 (.node 5 1 1 1 .leaf (.node 5 0 1 1 .leaf (.node 5 2 1 1 .leaf (.node
  5 0 1 1 .leaf (.node 5 4 2 1 .leaf (.node 1 5 1 2 (.node 2 5 1 2 (.node 5 6 1 1 .leaf (.node 0 5 1
  1 (.node 5 3 2 1 (.node 6 3 1 1 (.node 3 0 7 3 .leaf .leaf) (.node 5 6 1 1 .leaf .leaf)) (.node 5
  2 1 1 .leaf (.node 4 5 1 1 (.node 5 0 1 1 .leaf (.node 5 2 1 1 .leaf (.node 5 1 4 1 (.node 6 3 2 1
  .leaf .leaf) (.node 5 2 6 1 (.node 6 3 2 1 .leaf .leaf) (.node 5 4 4 1 (.node 6 3 2 1 .leaf .leaf)
  (.node 5 0 9 2 (.node 3 6 1 1 .leaf .leaf) (.node 5 6 2 1 (.node 0 3 1 2 (.node 6 3 2 1 (.node 5 3
  1 1 .leaf .leaf) (.node 0 6 1 11 (.node 2 6 1 5 .leaf .leaf) .leaf)) .leaf) (.node 5 3 2 1 (.node
  6 3 1 1 .leaf (.node 6 1 2 1 .leaf .leaf)) (.node 0 3 1 2 (.node 5 1 5 1 .leaf (.node 5 2 7 1
  .leaf (.node 5 4 5 1 .leaf (.node 5 0 13 1 .leaf (.node 5 3 3 1 .leaf (.node 6 5 1 1 (.node 5 1 5
  1 .leaf (.node 5 2 8 1 .leaf .leaf)) (.node 3 6 1 6 .leaf .leaf))))))) .leaf))))))))) .leaf)))
  .leaf)) .leaf) .leaf)))))) (.node 0 3 1 1 (.node 1 4 1 1 (.node 0 4 1 1 (.node 3 6 2 1 .leaf
  (.node 5 2 2 1 .leaf (.node 1 3 2 7 (.node 4 3 1 2 (.node 5 0 3 1 .leaf .leaf) .leaf) .leaf)))
  .leaf) .leaf) .leaf)) (.node 2 0 1 1 (.node 3 5 1 1 (.node 5 1 1 1 .leaf (.node 5 0 2 1 .leaf
  (.node 5 2 2 1 .leaf (.node 4 5 1 2 (.node 1 5 1 2 (.node 6 5 1 1 (.node 5 2 2 1 .leaf (.node 0 5
  1 1 (.node 5 3 2 1 (.node 3 6 1 1 (.node 5 1 5 3 .leaf .leaf) (.node 0 3 3 7 .leaf .leaf)) (.node
  5 1 2 1 .leaf (.node 5 0 1 1 .leaf (.node 5 2 2 1 .leaf (.node 5 4 4 1 .leaf (.node 5 1 6 1 (.node
  6 3 2 1 .leaf .leaf) (.node 0 1 1 1 (.node 2 5 1 6 (.node 2 1 1 1 (.node 5 6 2 1 (.node 3 6 1 1
  (.node 6 1 5 1 .leaf (.node 2 6 3 32 (.node 0 6 1 8 .leaf .leaf) .leaf)) (.node 5 3 1 1 .leaf
  .leaf)) (.node 5 3 2 1 (.node 6 3 1 1 .leaf .leaf) (.node 5 0 11 1 .leaf (.node 5 4 5 1 .leaf
  (.node 5 1 7 1 .leaf (.node 5 2 13 1 .leaf (.node 0 4 1 1 (.node 5 3 3 1 .leaf (.node 6 5 1 1
  (.node 5 0 18 1 .leaf (.node 5 4 5 1 .leaf (.node 5 1 8 1 .leaf (.node 5 2 15 1 .leaf .leaf))))
  (.node 3 6 1 6 .leaf .leaf))) .leaf))))))) .leaf) .leaf) (.node 5 0 9 2 .leaf (.node 2 5 1 6 .leaf
  .leaf))))))))) .leaf)) .leaf) .leaf) .leaf)))) (.node 0 1 1 1 (.node 2 1 1 1 (.node 3 6 2 1 .leaf
  (.node 4 3 1 2 (.node 0 4 1 1 .leaf .leaf) .leaf)) .leaf) .leaf)) (.node 3 5 1 1 (.node 2 5 1 1
  (.node 5 1 1 1 (.node 2 3 1 1 (.node 6 1 3 1 .leaf .leaf) .leaf) (.node 5 0 2 1 (.node 3 6 2 3
  .leaf .leaf) (.node 4 5 1 2 (.node 5 1 3 1 .leaf (.node 5 0 2 1 .leaf (.node 5 6 1 1 (.node 3 6 2
  3 .leaf .leaf) (.node 4 5 1 1 (.node 5 2 1 1 (.node 6 3 1 1 .leaf .leaf) (.node 5 3 2 1 (.node 6 3
  1 1 (.node 2 3 3 4 .leaf .leaf) (.node 6 2 5 4 .leaf .leaf)) (.node 5 1 1 1 .leaf (.node 5 0 2 1
  .leaf (.node 5 2 5 2 (.node 6 3 1 1 .leaf (.node 2 3 1 1 .leaf .leaf)) (.node 0 1 1 1 (.node 5 1 6
  1 (.node 3 6 1 2 .leaf .leaf) (.node 5 0 12 1 (.node 3 6 1 2 .leaf .leaf) (.node 5 4 4 1 (.node 2
  4 6 11 .leaf .leaf) (.node 5 6 2 1 (.node 2 3 1 2 (.node 0 3 1 2 (.node 3 6 1 1 (.node 6 2 7 1
  .leaf (.node 1 6 2 11 (.node 6 0 43 3 .leaf .leaf) .leaf)) (.node 5 3 1 1 .leaf .leaf)) .leaf)
  .leaf) (.node 2 3 1 2 (.node 5 3 2 1 (.node 6 3 1 1 .leaf .leaf) (.node 2 5 1 9 (.node 5 1 7 1
  .leaf (.node 5 0 14 1 .leaf (.node 5 4 5 1 .leaf (.node 5 3 3 1 .leaf (.node 6 5 1 1 (.node 5 1 8
  1 .leaf (.node 5 0 15 1 .leaf (.node 5 4 4 1 .leaf (.node 5 2 10 1 .leaf .leaf)))) (.node 6 2 10 1
  .leaf .leaf)))))) .leaf)) .leaf))))) (.node 5 4 4 1 .leaf .leaf))))))) .leaf)))) .leaf))) (.node 2
  3 1 1 (.node 5 3 1 1 (.node 6 1 3 1 .leaf .leaf) .leaf) .leaf)) (.node 0 1 1 1 (.node 2 3 1 1
  (.node 0 3 1 2 (.node 3 1 1 1 (.node 2 6 1 2 .leaf .leaf) (.node 6 3 1 1 (.node 4 3 1 2 .leaf
  .leaf) (.node 2 6 1 2 .leaf .leaf))) (.node 2 6 1 2 .leaf .leaf)) (.node 2 5 1 1 (.node 3 6 1 2
  .leaf .leaf) .leaf)) (.node 2 3 1 1 .leaf .leaf))))

set_option maxRecDepth 100000 in
theorem go7_20 :
    goR 16 323904 224 360 wt7 31680 part7_20 (cutL 2 4 1 2 4 (cutL 1 4 1 2 1 (cutL 0 4 1 2 0 (cutL 6
    4 1 1 6 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7)))))) = true := by
  decide +kernel

def part7_21 : Tree :=
  .node 5 1 1 1 (.node 2 4 1 1 (.node 0 1 1 1 (.node 1 4 1 1 (.node 5 3 3 4 .leaf .leaf) (.node 1 3
  1 1 .leaf .leaf)) (.node 0 5 1 1 (.node 5 3 3 4 .leaf .leaf) .leaf)) (.node 0 1 1 1 (.node 2 0 1 1
  (.node 3 1 1 1 .leaf .leaf) (.node 3 1 1 1 .leaf (.node 5 3 1 1 (.node 1 2 1 1 (.node 2 3 1 1
  (.node 0 3 2 7 .leaf .leaf) .leaf) .leaf) .leaf))) (.node 2 0 1 1 (.node 3 0 1 1 .leaf (.node 5 3
  3 4 .leaf .leaf)) (.node 2 1 1 1 (.node 0 5 1 1 .leaf .leaf) (.node 0 5 1 1 (.node 5 2 1 1 (.node
  2 3 1 1 .leaf .leaf) .leaf) .leaf))))) (.node 2 4 1 1 (.node 3 5 1 1 (.node 5 4 1 1 (.node 0 1 1 1
  .leaf .leaf) (.node 5 0 1 1 (.node 3 1 1 1 .leaf .leaf) (.node 5 2 2 1 (.node 0 1 1 1 .leaf .leaf)
  (.node 5 6 1 1 (.node 0 1 1 1 .leaf .leaf) (.node 5 0 1 1 .leaf (.node 4 5 1 2 (.node 2 5 1 1
  (.node 6 5 1 1 (.node 5 1 2 1 (.node 0 1 1 1 .leaf .leaf) (.node 0 3 1 1 (.node 5 3 2 1 (.node 0 1
  1 1 .leaf .leaf) (.node 1 3 1 1 (.node 3 4 1 1 .leaf (.node 0 1 1 1 (.node 6 3 1 1 .leaf .leaf)
  (.node 6 3 1 1 (.node 5 2 5 1 .leaf .leaf) .leaf))) .leaf)) .leaf)) (.node 0 1 1 1 .leaf .leaf))
  .leaf) .leaf)))))) (.node 0 1 1 1 (.node 3 4 1 1 .leaf (.node 3 1 4 3 .leaf .leaf)) (.node 0 3 1 2
  (.node 3 4 1 1 .leaf .leaf) .leaf))) (.node 2 0 1 1 (.node 3 5 1 1 (.node 5 0 1 1 (.node 1 3 1 1
  (.node 3 0 5 3 .leaf .leaf) .leaf) (.node 5 4 2 1 (.node 0 1 1 1 .leaf .leaf) (.node 5 2 2 1
  (.node 0 1 1 1 .leaf .leaf) (.node 6 5 1 1 (.node 0 5 1 1 (.node 4 5 1 1 (.node 5 1 2 1 (.node 1 3
  1 1 (.node 0 1 1 1 .leaf .leaf) .leaf) (.node 0 3 1 1 (.node 5 6 3 1 .leaf (.node 2 5 1 5 (.node 5
  3 2 1 .leaf (.node 1 3 1 1 (.node 4 5 1 5 (.node 5 0 5 1 .leaf (.node 5 2 6 1 .leaf (.node 5 1 4 1
  .leaf .leaf))) .leaf) .leaf)) .leaf)) (.node 0 1 1 1 .leaf .leaf))) .leaf) .leaf) (.node 0 1 1 1
  .leaf .leaf))))) (.node 3 0 1 1 (.node 1 5 1 1 .leaf .leaf) (.node 1 3 3 4 (.node 2 3 1 3 (.node 5
  6 4 3 .leaf .leaf) .leaf) .leaf))) (.node 3 5 1 1 (.node 2 5 1 1 (.node 0 1 1 1 (.node 5 6 1 1
  (.node 1 2 1 1 (.node 3 6 4 3 .leaf .leaf) .leaf) (.node 5 4 2 1 (.node 3 1 1 1 .leaf .leaf)
  (.node 5 0 2 1 (.node 3 1 1 1 .leaf .leaf) (.node 4 5 1 1 (.node 6 5 1 1 (.node 5 1 2 1 (.node 1 2
  1 1 .leaf .leaf) (.node 5 2 1 1 .leaf (.node 5 0 7 1 .leaf (.node 3 5 1 2 (.node 5 6 1 1 .leaf
  (.node 5 4 5 1 .leaf (.node 5 2 5 2 .leaf (.node 1 5 1 3 (.node 6 5 1 4 (.node 5 0 9 1 .leaf
  (.node 5 4 6 1 .leaf (.node 5 3 2 1 .leaf (.node 5 2 4 1 .leaf .leaf)))) .leaf) .leaf)))) (.node 3
  1 5 3 .leaf .leaf))))) (.node 3 1 1 1 .leaf .leaf)) .leaf)))) (.node 5 6 1 1 .leaf (.node 5 4 2 1
  .leaf (.node 5 0 2 1 .leaf (.node 5 1 6 1 .leaf (.node 5 2 2 1 .leaf (.node 3 5 1 2 (.node 5 6 1 1
  .leaf (.node 5 4 5 1 .leaf (.node 5 0 5 1 .leaf (.node 5 6 3 1 .leaf (.node 5 1 8 1 .leaf (.node 2
  3 1 1 (.node 5 0 13 2 .leaf (.node 5 4 6 1 .leaf (.node 5 3 2 1 .leaf (.node 5 2 4 1 .leaf (.node
  5 6 3 1 .leaf .leaf))))) .leaf)))))) (.node 2 3 1 1 .leaf .leaf)))))))) (.node 0 1 1 1 (.node 3 2
  1 1 .leaf (.node 3 1 1 1 .leaf .leaf)) (.node 2 3 1 1 .leaf .leaf))) (.node 0 1 1 1 (.node 1 2 1 1
  (.node 5 2 1 1 (.node 2 3 1 1 .leaf .leaf) (.node 1 3 1 2 (.node 6 2 1 1 .leaf .leaf) .leaf))
  .leaf) (.node 2 5 1 1 (.node 6 2 1 1 .leaf .leaf) .leaf)))))

set_option maxRecDepth 100000 in
theorem go7_21 :
    goR 16 323904 224 360 wt7 31680 part7_21 (cutL 6 1 1 1 6 (cutL 1 4 1 2 4 (cutL 0 4 1 2 0 (cutL 6
    4 1 1 6 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7)))))) = true := by
  decide +kernel

def part7_22 : Tree :=
  .node 2 4 1 1 (.node 3 5 1 1 (.node 6 5 1 1 (.node 5 4 3 1 .leaf (.node 5 2 13 3 .leaf (.node 1 5
  1 2 (.node 5 0 7 2 .leaf (.node 5 3 2 1 .leaf (.node 5 1 3 1 .leaf (.node 0 3 1 2 (.node 5 2 17 1
  .leaf (.node 5 4 4 1 .leaf (.node 5 6 2 1 .leaf (.node 0 5 1 11 .leaf .leaf)))) .leaf)))) .leaf)))
  .leaf) (.node 6 3 1 1 (.node 0 3 1 2 .leaf .leaf) .leaf)) (.node 2 0 1 1 (.node 3 5 1 1 (.node 5 4
  13 3 .leaf (.node 5 1 1 1 .leaf (.node 0 5 1 2 (.node 5 2 14 3 .leaf (.node 6 5 1 1 (.node 1 5 1 3
  (.node 5 3 2 1 .leaf (.node 5 0 4 1 .leaf (.node 5 4 17 1 .leaf (.node 5 2 17 1 .leaf (.node 5 6 2
  1 .leaf (.node 5 3 2 1 .leaf .leaf)))))) .leaf) .leaf)) .leaf))) (.node 6 3 1 1 (.node 0 3 5 11
  .leaf .leaf) .leaf)) (.node 3 5 1 1 (.node 2 5 1 1 (.node 5 4 2 1 (.node 3 6 1 1 (.node 2 6 1 1
  .leaf .leaf) .leaf) (.node 5 1 1 1 (.node 3 6 1 1 (.node 6 2 5 3 .leaf .leaf) .leaf) (.node 5 0 2
  1 (.node 3 6 1 1 .leaf .leaf) (.node 5 1 1 1 .leaf (.node 5 4 2 1 .leaf (.node 5 0 2 1 .leaf
  (.node 5 6 1 1 (.node 2 3 1 1 .leaf .leaf) (.node 5 2 1 1 (.node 6 3 1 1 .leaf .leaf) (.node 5 3 2
  1 (.node 6 3 1 1 .leaf (.node 6 5 1 1 .leaf .leaf)) (.node 5 1 1 1 (.node 2 3 1 1 .leaf .leaf)
  (.node 5 4 1 1 (.node 3 0 9 5 .leaf .leaf) (.node 5 0 2 1 (.node 3 0 9 5 .leaf .leaf) (.node 5 2 5
  2 (.node 6 3 1 1 .leaf (.node 2 3 1 1 (.node 5 6 3 13 .leaf .leaf) .leaf)) (.node 5 4 6 1 (.node 3
  6 1 2 (.node 2 6 3 13 .leaf .leaf) .leaf) (.node 5 1 4 1 (.node 3 6 1 1 (.node 2 6 3 13 .leaf
  .leaf) .leaf) (.node 5 0 13 2 (.node 3 6 1 1 (.node 2 6 1 2 .leaf .leaf) .leaf) (.node 1 2 2 1
  (.node 5 6 2 1 (.node 2 3 1 2 (.node 1 3 1 4 (.node 0 3 1 4 (.node 4 3 1 2 (.node 3 6 1 1 (.node 6
  2 7 1 .leaf (.node 1 6 1 17 (.node 6 4 28 3 .leaf (.node 0 6 3 55 .leaf .leaf)) .leaf)) (.node 5 3
  1 1 .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (.node 2 3 1 2 (.node 1 3 1 4 (.node 5 3 2 1 (.node
  6 3 1 1 .leaf .leaf) (.node 0 3 1 4 (.node 5 4 7 1 .leaf (.node 2 5 1 9 (.node 5 1 21 1 .leaf
  (.node 5 0 25 1 .leaf (.node 4 3 1 2 (.node 6 5 1 1 (.node 5 3 3 1 .leaf (.node 5 4 12 1 .leaf
  (.node 5 2 10 1 .leaf (.node 5 1 20 1 .leaf .leaf)))) .leaf) .leaf))) .leaf)) .leaf)) .leaf)
  .leaf)) (.node 5 6 2 1 .leaf .leaf)))))))))))))))))) (.node 2 3 1 1 (.node 3 6 1 1 (.node 5 6 1 1
  (.node 2 6 1 2 .leaf .leaf) .leaf) .leaf) .leaf)) (.node 6 3 1 1 (.node 2 3 1 1 (.node 1 3 1 1
  (.node 0 3 1 3 (.node 4 3 2 5 .leaf .leaf) .leaf) .leaf) .leaf) (.node 2 6 1 1 (.node 5 6 1 1
  .leaf .leaf) .leaf))))

set_option maxRecDepth 100000 in
theorem go7_22 :
    goR 16 323904 224 360 wt7 31680 part7_22 (cutL 6 1 1 1 1 (cutL 1 4 1 2 4 (cutL 0 4 1 2 0 (cutL 6
    4 1 1 6 (cutL 6 2 1 1 2 (cutL 6 0 1 1 0 root7)))))) = true := by
  decide +kernel

def part7_23 : Tree :=
  .node 5 1 1 1 (.node 4 1 1 1 (.node 0 3 1 1 (.node 2 4 1 1 (.node 1 3 1 1 .leaf .leaf) (.node 1 3
  1 1 (.node 5 3 1 1 (.node 1 2 1 1 (.node 2 3 1 1 (.node 0 2 1 1 (.node 6 3 3 5 .leaf .leaf) .leaf)
  .leaf) .leaf) .leaf) .leaf)) (.node 2 4 1 1 .leaf .leaf)) (.node 0 3 1 1 (.node 2 4 1 1 (.node 4 3
  1 1 (.node 5 3 3 4 .leaf .leaf) .leaf) (.node 2 1 1 1 (.node 4 5 1 1 .leaf .leaf) (.node 4 5 1 1
  (.node 5 2 1 1 (.node 0 2 1 1 (.node 3 2 1 1 .leaf .leaf) .leaf) .leaf) (.node 0 2 1 1 (.node 2 3
  1 1 .leaf .leaf) .leaf)))) (.node 2 4 1 1 .leaf (.node 4 5 1 1 .leaf .leaf)))) (.node 5 0 1 1
  (.node 2 4 1 1 (.node 3 5 1 1 .leaf (.node 0 3 1 1 (.node 4 3 1 1 (.node 3 1 4 3 .leaf (.node 4 1
  3 1 .leaf .leaf)) .leaf) .leaf)) (.node 0 3 1 1 (.node 5 3 1 1 (.node 4 1 1 1 (.node 1 2 1 1
  (.node 3 2 1 1 .leaf (.node 0 2 1 1 (.node 6 2 1 1 .leaf .leaf) .leaf)) .leaf) (.node 2 3 1 1
  (.node 0 2 1 1 .leaf .leaf) .leaf)) (.node 4 1 1 1 .leaf .leaf)) .leaf)) (.node 2 4 1 1 (.node 0 3
  1 1 (.node 3 5 1 1 (.node 5 6 1 1 (.node 4 1 1 1 .leaf .leaf) (.node 5 2 2 1 (.node 4 1 1 1 .leaf
  .leaf) (.node 4 5 1 2 (.node 0 5 1 1 (.node 1 5 1 2 (.node 4 3 1 1 (.node 5 6 3 1 .leaf (.node 2 5
  1 5 (.node 0 5 2 7 (.node 5 3 2 1 .leaf (.node 1 3 1 1 (.node 4 5 1 5 (.node 2 1 1 1 (.node 4 1 1
  1 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) (.node 4 1 1 1 .leaf .leaf)) (.node 3 1 1 1
  .leaf (.node 5 3 4 7 .leaf .leaf))) (.node 4 1 1 1 .leaf .leaf)) (.node 3 1 1 1 .leaf .leaf))))
  (.node 4 3 1 1 (.node 3 1 4 3 .leaf (.node 6 3 3 5 (.node 3 2 3 1 .leaf (.node 4 1 3 1 .leaf
  .leaf)) .leaf)) (.node 5 1 1 1 .leaf .leaf))) (.node 4 1 1 1 (.node 2 1 1 1 .leaf .leaf) (.node 5
  6 1 1 .leaf (.node 0 6 1 1 (.node 5 2 9 2 .leaf .leaf) .leaf)))) (.node 0 3 1 1 (.node 3 5 1 1
  (.node 2 5 1 1 (.node 0 5 1 1 (.node 4 1 1 1 (.node 5 6 1 1 (.node 3 1 1 1 .leaf .leaf) (.node 5 4
  2 1 (.node 3 1 1 1 .leaf .leaf) (.node 6 5 1 1 (.node 5 1 2 1 (.node 1 2 1 1 (.node 3 1 7 4 .leaf
  .leaf) .leaf) (.node 5 0 1 1 .leaf (.node 5 2 1 1 (.node 1 3 3 5 .leaf .leaf) (.node 5 4 7 1 .leaf
  (.node 3 5 1 2 (.node 5 0 4 1 .leaf (.node 5 6 3 1 .leaf (.node 5 2 2 1 .leaf (.node 5 1 3 1 .leaf
  (.node 2 3 1 1 (.node 5 4 9 1 .leaf (.node 3 5 1 2 (.node 5 6 3 1 .leaf (.node 5 0 9 2 .leaf
  (.node 5 2 4 1 .leaf .leaf))) .leaf)) .leaf))))) (.node 1 3 3 5 (.node 6 3 4 7 .leaf .leaf)
  .leaf)))))) (.node 3 1 1 1 .leaf .leaf)))) (.node 5 6 1 1 .leaf (.node 5 4 2 1 .leaf (.node 5 1 6
  1 .leaf (.node 2 5 1 2 (.node 5 6 1 1 .leaf (.node 5 3 2 1 (.node 2 3 1 1 .leaf .leaf) (.node 5 0
  7 2 .leaf (.node 5 4 5 1 .leaf (.node 5 6 3 1 .leaf (.node 5 1 8 1 .leaf (.node 5 0 9 1 .leaf
  (.node 2 3 1 1 (.node 5 4 6 1 .leaf (.node 5 3 2 1 .leaf (.node 5 2 4 1 .leaf (.node 5 6 7 2 .leaf
  .leaf)))) .leaf)))))))) .leaf))))) (.node 4 1 1 1 (.node 3 1 1 1 .leaf .leaf) .leaf)) (.node 4 1 1
  1 (.node 3 2 1 1 .leaf (.node 3 1 1 1 .leaf .leaf)) (.node 3 2 1 1 .leaf .leaf))) (.node 4 1 1 1
  (.node 1 2 1 1 (.node 5 2 1 1 (.node 3 2 1 1 .leaf (.node 1 3 1 2 .leaf .leaf)) (.node 1 3 1 2
  (.node 6 2 1 1 (.node 4 3 1 4 .leaf .leaf) .leaf) .leaf)) .leaf) (.node 2 3 1 1 (.node 6 2 1 1
  (.node 0 6 1 1 (.node 3 4 3 1 .leaf (.node 1 3 1 4 .leaf .leaf)) .leaf) .leaf) .leaf))) (.node 2 5
  1 1 (.node 4 1 1 1 (.node 5 1 2 1 .leaf (.node 5 6 8 3 .leaf (.node 5 0 1 1 .leaf (.node 3 5 1 1
  (.node 5 4 6 1 .leaf (.node 2 5 1 2 (.node 5 3 7 2 .leaf .leaf) .leaf)) .leaf)))) (.node 0 6 1 1
  (.node 3 6 1 1 (.node 6 5 1 2 (.node 5 4 9 2 .leaf (.node 5 1 6 1 .leaf (.node 5 3 16 3 .leaf
  (.node 5 2 1 1 .leaf (.node 5 0 13 3 .leaf .leaf))))) .leaf) .leaf) .leaf)) .leaf))))

set_option maxRecDepth 100000 in
theorem go7_23 :
    goR 16 323904 224 360 wt7 31680 part7_23 (cutL 6 1 1 1 6 (cutL 0 4 1 2 4 (cutL 6 4 1 1 6 (cutL 6
    2 1 1 2 (cutL 6 0 1 1 0 root7))))) = true := by
  decide +kernel

end Shepp.Small.Fast
