import Shepp.Small.CertificateSevenRoot

/-!
# The certificate for seven magnitudes, part 1 of 3

The tree has 3801 leaves. It is cut into 34 parts, which are checked one by one, because the kernel keeps
all numbers of a theorem in memory until it is done with it. `part7_n` is the `n`-th part, and `go7_n` says
that it passes the check at its place in the tree. The trees were found by a search outside Lean.
-/

namespace Shepp.Small.Fast

def part7_0 : Tree :=
  .node 5 0 1 2 (.node 0 3 1 1 (.node 3 5 1 1 .leaf (.node 6 3 1 1 (.node 3 1 1 1 .leaf .leaf)
  .leaf)) .leaf) (.node 5 2 1 1 (.node 3 0 1 1 .leaf (.node 6 3 1 1 (.node 1 3 1 1 .leaf .leaf)
  .leaf)) (.node 5 1 1 1 (.node 3 0 1 1 .leaf (.node 6 3 1 1 (.node 1 3 1 1 .leaf .leaf) .leaf))
  (.node 3 0 1 1 (.node 6 5 1 2 (.node 5 4 1 1 .leaf (.node 5 2 1 1 .leaf (.node 3 1 1 1 .leaf
  .leaf))) .leaf) (.node 6 3 1 1 (.node 5 4 1 1 (.node 3 5 1 1 .leaf .leaf) (.node 5 2 1 1 (.node 3
  1 4 3 .leaf .leaf) (.node 5 6 1 1 (.node 3 1 4 3 .leaf .leaf) (.node 5 0 2 1 .leaf (.node 3 5 1 1
  (.node 6 5 1 1 (.node 5 1 2 1 .leaf (.node 5 4 3 1 .leaf (.node 5 2 7 2 .leaf (.node 6 1 1 1
  (.node 5 0 5 1 .leaf (.node 3 5 1 2 (.node 6 5 1 6 (.node 5 1 3 1 .leaf .leaf) .leaf) .leaf))
  .leaf)))) .leaf) (.node 3 4 1 1 .leaf .leaf)))))) (.node 5 6 2 1 .leaf (.node 5 4 2 1 .leaf (.node
  5 3 5 2 .leaf (.node 5 2 1 1 .leaf .leaf))))))))

set_option maxRecDepth 100000 in
theorem go7_0 :
    goR 16 323904 224 360 wt7 31680 part7_0 (cutL 2 0 1 1 2 (cutL 4 0 1 1 4 (cutL 6 0 1 1 6 root7)))
    = true := by
  decide +kernel

def part7_1 : Tree :=
  .node 6 3 1 1 (.node 3 1 1 1 (.node 6 2 1 2 (.node 4 2 1 2 .leaf .leaf) (.node 6 5 1 1 .leaf
  .leaf)) (.node 4 2 1 2 (.node 6 2 1 2 .leaf (.node 6 5 1 1 .leaf (.node 6 4 1 1 .leaf .leaf)))
  (.node 5 4 1 1 (.node 4 3 1 1 (.node 0 3 1 2 (.node 6 3 3 5 (.node 4 1 1 1 (.node 6 1 1 3 (.node 5
  3 4 11 (.node 6 2 1 3 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node 6 5 1 1 .leaf
  (.node 6 1 1 1 (.node 0 3 1 2 (.node 6 2 1 1 .leaf (.node 6 4 1 1 .leaf .leaf)) .leaf) .leaf)))))
  (.node 6 2 1 2 (.node 1 3 1 1 .leaf (.node 4 2 1 2 .leaf (.node 5 1 1 2 .leaf .leaf))) (.node 6 5
  1 1 (.node 3 5 1 1 .leaf .leaf) .leaf))

set_option maxRecDepth 100000 in
theorem go7_1 :
    goR 16 323904 224 360 wt7 31680 part7_1 (cutL 5 2 1 2 5 (cutL 2 0 1 1 0 (cutL 4 0 1 1 4 (cutL 6
    0 1 1 6 root7)))) = true := by
  decide +kernel

def part7_2 : Tree :=
  .node 5 0 1 1 (.node 6 2 1 1 (.node 1 3 1 1 (.node 4 2 1 1 .leaf (.node 6 4 1 1 (.node 4 3 1 1
  .leaf .leaf) .leaf)) .leaf) (.node 6 3 1 1 (.node 1 2 1 1 .leaf (.node 2 4 1 1 (.node 3 1 1 1
  .leaf .leaf) .leaf)) .leaf)) (.node 5 1 1 1 (.node 6 2 1 1 (.node 1 3 1 1 (.node 4 2 1 1 (.node 5
  3 3 4 .leaf .leaf) (.node 6 4 1 1 (.node 1 2 1 1 (.node 3 5 4 3 .leaf .leaf) .leaf) (.node 3 5 4 3
  .leaf .leaf))) .leaf) (.node 6 3 1 1 (.node 2 4 1 1 (.node 3 1 1 1 .leaf .leaf) (.node 1 2 1 1
  .leaf .leaf)) .leaf)) (.node 6 2 1 1 (.node 5 4 1 1 (.node 3 5 1 1 (.node 1 3 1 1 .leaf (.node 4 2
  1 1 .leaf .leaf)) (.node 4 3 1 1 (.node 1 3 1 1 (.node 2 3 3 5 (.node 0 3 1 2 (.node 4 1 1 1
  (.node 5 2 3 1 (.node 4 2 3 1 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node 2 4 1 1 .leaf
  .leaf)) (.node 4 2 1 1 .leaf .leaf))) (.node 5 0 1 1 (.node 4 2 1 1 .leaf (.node 4 3 1 1 (.node 6
  4 1 1 .leaf .leaf) .leaf)) (.node 5 6 1 1 (.node 4 2 1 1 .leaf (.node 4 3 1 1 (.node 1 3 3 4
  (.node 6 4 1 1 (.node 5 4 1 1 .leaf .leaf) .leaf) .leaf) .leaf)) (.node 4 2 1 1 (.node 2 5 1 1
  (.node 3 5 1 1 (.node 6 5 1 1 (.node 4 5 1 2 (.node 5 1 2 1 (.node 3 1 1 1 .leaf (.node 3 0 5 3
  .leaf .leaf)) (.node 5 0 7 2 (.node 3 0 5 3 .leaf .leaf) (.node 6 5 1 5 (.node 5 2 4 1 .leaf
  (.node 5 3 2 1 (.node 1 3 1 1 .leaf .leaf) (.node 5 4 6 1 .leaf (.node 5 1 3 1 .leaf (.node 0 5 1
  9 (.node 5 6 13 2 .leaf (.node 5 3 2 1 .leaf (.node 5 4 8 1 .leaf .leaf))) .leaf))))) .leaf)))
  .leaf) .leaf) (.node 3 1 4 3 .leaf .leaf)) .leaf) (.node 3 5 1 1 (.node 5 4 1 1 (.node 3 1 1 1
  .leaf (.node 4 1 1 1 (.node 6 5 1 1 .leaf .leaf) .leaf)) (.node 2 5 1 2 (.node 6 5 1 1 (.node 5 1
  2 1 (.node 3 1 1 1 .leaf (.node 6 4 1 1 (.node 0 3 3 5 .leaf .leaf) (.node 0 3 3 5 .leaf .leaf)))
  (.node 5 0 2 1 (.node 6 4 1 1 (.node 0 3 3 5 .leaf .leaf) .leaf) (.node 5 6 2 1 (.node 1 3 1 1
  (.node 6 4 1 1 .leaf .leaf) .leaf) (.node 5 2 2 1 (.node 6 4 1 1 .leaf .leaf) (.node 5 6 1 1
  (.node 3 4 7 4 .leaf .leaf) (.node 5 4 2 1 (.node 6 4 1 1 .leaf (.node 6 5 1 1 .leaf .leaf))
  (.node 5 3 2 1 (.node 6 4 1 1 (.node 1 3 4 7 .leaf .leaf) .leaf) (.node 1 3 1 1 (.node 5 0 2 1
  .leaf (.node 5 6 1 1 .leaf (.node 6 3 1 1 (.node 5 2 6 1 .leaf (.node 4 5 1 4 (.node 0 3 1 2
  (.node 6 4 1 1 (.node 5 1 4 1 .leaf (.node 5 3 2 1 .leaf (.node 5 0 15 2 .leaf (.node 5 6 11 1
  .leaf .leaf)))) (.node 5 6 15 2 .leaf (.node 5 1 4 1 .leaf (.node 3 5 1 2 (.node 5 0 15 2 .leaf
  .leaf) .leaf)))) .leaf) (.node 6 4 1 1 .leaf .leaf))) .leaf))) (.node 6 4 1 1 .leaf .leaf)))))))))
  (.node 3 1 1 1 .leaf (.node 4 3 1 1 (.node 6 3 4 9 .leaf .leaf) .leaf))) (.node 6 4 1 1 .leaf
  .leaf))) (.node 3 4 1 1 (.node 6 4 1 1 .leaf (.node 6 3 1 1 .leaf .leaf)) (.node 6 4 1 1 (.node 1
  3 3 4 .leaf .leaf) (.node 1 3 3 4 .leaf .leaf)))))))) (.node 6 3 1 1 (.node 5 4 1 1 (.node 3 5 1 1
  (.node 2 4 1 1 .leaf .leaf) (.node 1 2 1 1 .leaf (.node 2 4 1 1 .leaf .leaf))) (.node 5 0 1 1
  (.node 2 4 1 1 (.node 1 3 3 4 .leaf .leaf) .leaf) (.node 5 6 1 1 (.node 2 4 1 1 (.node 1 3 3 4
  .leaf .leaf) .leaf) (.node 5 2 1 1 (.node 4 3 1 1 (.node 3 1 4 3 .leaf (.node 2 4 1 1 (.node 5 4 1
  1 .leaf .leaf) .leaf)) .leaf) (.node 3 5 1 1 (.node 2 4 1 1 (.node 1 3 1 1 (.node 5 4 3 1 .leaf
  (.node 5 6 3 1 .leaf (.node 0 3 1 2 (.node 2 5 1 7 (.node 5 1 3 1 .leaf (.node 0 5 1 6 (.node 5 3
  2 1 .leaf (.node 6 5 1 4 .leaf .leaf)) .leaf)) .leaf) .leaf))) .leaf) (.node 6 5 1 1 (.node 1 2 1
  1 (.node 0 3 1 2 (.node 4 5 1 1 (.node 6 2 1 1 (.node 5 2 19 4 .leaf (.node 5 1 13 2 .leaf (.node
  5 6 8 1 .leaf (.node 5 4 15 2 .leaf (.node 5 0 6 1 .leaf (.node 5 3 2 1 .leaf .leaf)))))) .leaf)
  .leaf) .leaf) (.node 5 1 2 1 .leaf (.node 5 2 13 2 .leaf (.node 5 0 2 1 .leaf (.node 5 4 22 3
  .leaf (.node 5 3 2 1 .leaf (.node 5 6 7 2 .leaf (.node 5 0 4 1 .leaf .leaf)))))))) .leaf)) (.node
  2 4 1 1 (.node 1 3 3 4 .leaf .leaf) (.node 1 2 1 1 .leaf .leaf))))))) (.node 6 5 1 1 (.node 0 5 1
  1 (.node 2 5 1 2 (.node 2 4 1 1 (.node 1 2 1 1 (.node 5 4 1 1 .leaf .leaf) (.node 5 4 2 1 .leaf
  (.node 5 3 1 1 .leaf .leaf))) (.node 3 5 1 2 (.node 5 1 2 1 .leaf (.node 6 2 1 1 (.node 1 2 1 1
  .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf))))

set_option maxRecDepth 100000 in
theorem go7_2 :
    goR 16 323904 224 360 wt7 31680 part7_2 (cutL 5 2 1 2 2 (cutL 2 0 1 1 0 (cutL 4 0 1 1 4 (cutL 6
    0 1 1 6 root7)))) = true := by
  decide +kernel

def part7_3 : Tree :=
  .node 6 3 1 1 (.node 3 1 1 1 (.node 6 2 1 2 (.node 0 2 1 2 .leaf .leaf) (.node 0 5 1 1 (.node 6 5
  1 1 .leaf .leaf) (.node 2 0 1 1 .leaf .leaf))) (.node 0 2 1 2 (.node 6 2 1 2 .leaf (.node 6 5 1 1
  .leaf (.node 6 4 1 1 .leaf (.node 6 0 1 1 .leaf .leaf)))) (.node 5 0 1 1 (.node 0 3 1 1 (.node 6 4
  1 1 .leaf (.node 6 3 3 5 (.node 0 1 1 1 (.node 6 1 1 3 (.node 6 2 1 3 .leaf (.node 6 5 1 3 .leaf
  .leaf)) .leaf) .leaf) .leaf)) (.node 6 4 4 5 .leaf .leaf)) (.node 6 5 1 1 .leaf (.node 6 4 1 1
  .leaf (.node 6 1 1 1 (.node 6 2 1 1 .leaf (.node 6 0 1 1 .leaf .leaf)) .leaf)))))) (.node 6 2 1 2
  (.node 3 2 1 2 (.node 0 2 1 2 .leaf .leaf) (.node 0 5 1 1 .leaf (.node 3 4 1 1 .leaf .leaf)))
  (.node 1 3 1 1 (.node 5 0 1 1 .leaf .leaf) (.node 5 0 1 1 (.node 2 0 1 1 (.node 6 4 1 1 .leaf
  .leaf) .leaf) (.node 6 5 1 1 .leaf (.node 4 6 1 1 .leaf .leaf)))))

set_option maxRecDepth 100000 in
theorem go7_3 :
    goR 16 323904 224 360 wt7 31680 part7_3 (cutL 5 2 1 2 5 (cutL 4 2 1 1 4 (cutL 4 0 1 1 0 (cutL 6
    0 1 1 6 root7)))) = true := by
  decide +kernel

def part7_4 : Tree :=
  .node 6 3 1 1 (.node 2 0 1 1 (.node 3 1 1 1 .leaf (.node 5 3 1 1 (.node 0 3 1 1 (.node 6 4 1 1
  .leaf (.node 6 2 1 1 .leaf .leaf)) (.node 6 4 1 1 .leaf .leaf)) (.node 6 4 3 4 .leaf .leaf)))
  (.node 6 2 1 1 (.node 1 3 1 1 (.node 5 3 3 4 .leaf .leaf) .leaf) (.node 3 1 1 1 .leaf (.node 5 3 1
  1 (.node 6 4 1 1 .leaf (.node 6 0 1 1 .leaf .leaf)) .leaf)))) (.node 2 0 1 1 (.node 6 4 1 1 .leaf
  (.node 6 2 1 1 .leaf .leaf)) (.node 6 2 1 1 (.node 3 2 1 1 .leaf .leaf) (.node 6 4 1 1 .leaf
  (.node 6 0 1 1 .leaf .leaf))))

set_option maxRecDepth 100000 in
theorem go7_4 :
    goR 16 323904 224 360 wt7 31680 part7_4 (cutL 5 1 1 1 5 (cutL 5 2 1 2 2 (cutL 4 2 1 1 4 (cutL 4
    0 1 1 0 (cutL 6 0 1 1 6 root7))))) = true := by
  decide +kernel

def part7_5 : Tree :=
  .node 6 5 1 1 (.node 5 0 1 1 (.node 3 0 1 1 (.node 2 0 1 1 (.node 6 4 1 1 .leaf .leaf) (.node 1 3
  1 1 (.node 4 6 3 2 .leaf .leaf) (.node 6 4 1 1 .leaf (.node 2 5 1 1 .leaf .leaf)))) (.node 6 4 1 1
  (.node 2 5 1 1 (.node 3 1 1 1 .leaf (.node 5 4 1 1 .leaf .leaf)) (.node 2 0 1 1 (.node 1 4 1 1
  .leaf .leaf) (.node 6 2 1 1 (.node 3 1 1 1 .leaf .leaf) (.node 3 1 1 1 .leaf .leaf)))) (.node 6 2
  1 1 (.node 3 1 1 1 (.node 2 5 7 10 .leaf .leaf) (.node 5 1 1 1 (.node 3 2 2 1 .leaf (.node 0 2 1 1
  (.node 2 5 1 1 .leaf .leaf) .leaf)) .leaf)) (.node 2 5 1 1 .leaf .leaf)))) (.node 2 0 1 1 (.node 5
  4 2 1 (.node 6 4 1 1 (.node 1 3 1 1 (.node 4 3 1 1 .leaf .leaf) .leaf) (.node 1 3 1 1 (.node 0 1 1
  1 (.node 6 5 1 1 .leaf .leaf) .leaf) .leaf)) (.node 6 5 1 1 (.node 0 5 1 1 (.node 2 5 1 1 (.node 5
  1 2 1 (.node 1 3 1 1 (.node 5 3 1 1 (.node 0 3 1 1 (.node 6 4 1 1 .leaf .leaf) .leaf) .leaf)
  .leaf) (.node 6 5 2 7 (.node 5 3 2 1 (.node 0 1 1 1 (.node 6 1 1 2 (.node 2 1 1 1 (.node 6 4 1 2
  (.node 1 3 4 7 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node 5 2 2 1 (.node 0 3 1 1 (.node 1 3 1
  1 (.node 6 4 1 2 .leaf .leaf) .leaf) .leaf) (.node 5 0 2 1 (.node 6 4 1 2 .leaf (.node 6 2 1 2
  .leaf .leaf)) (.node 5 4 3 1 (.node 6 4 1 2 .leaf (.node 1 3 1 1 .leaf .leaf)) (.node 1 3 1 1
  (.node 2 3 1 2 (.node 0 1 1 1 (.node 5 6 9 1 .leaf (.node 5 2 10 1 .leaf (.node 5 0 7 1 .leaf
  (.node 5 1 4 1 .leaf (.node 3 5 1 2 (.node 5 4 4 1 .leaf (.node 6 1 1 2 (.node 5 2 12 1 .leaf
  (.node 6 4 1 2 .leaf (.node 6 2 1 2 .leaf .leaf))) .leaf)) .leaf))))) (.node 5 0 4 1 .leaf .leaf))
  .leaf) (.node 5 2 6 1 .leaf (.node 5 1 3 1 .leaf .leaf))))))) (.node 1 3 1 1 (.node 0 1 1 1 (.node
  5 3 2 11 (.node 6 4 1 1 .leaf .leaf) (.node 6 4 1 1 .leaf .leaf)) .leaf) .leaf))) (.node 1 3 1 1
  (.node 6 4 1 1 .leaf .leaf) .leaf)) (.node 1 3 1 1 (.node 0 1 1 1 (.node 6 4 1 1 .leaf .leaf)
  .leaf) .leaf)) (.node 1 3 1 1 (.node 0 1 1 1 (.node 6 1 1 1 .leaf .leaf) .leaf) .leaf))) (.node 6
  2 1 1 (.node 4 5 1 2 (.node 6 5 1 1 (.node 5 1 2 1 (.node 3 1 1 1 .leaf .leaf) (.node 5 0 17 3
  .leaf (.node 5 2 4 1 .leaf (.node 5 6 20 3 .leaf (.node 5 3 2 1 (.node 3 1 5 3 .leaf .leaf) (.node
  5 4 3 1 .leaf (.node 5 1 3 1 .leaf (.node 5 0 19 1 .leaf (.node 5 6 22 1 .leaf (.node 5 3 2 1
  .leaf .leaf)))))))))) .leaf) (.node 4 1 1 1 .leaf .leaf)) (.node 4 5 1 2 (.node 0 5 1 1 (.node 6 5
  1 1 (.node 2 5 1 1 (.node 5 1 2 1 (.node 3 1 1 1 .leaf (.node 5 3 1 1 (.node 6 4 1 1 .leaf .leaf)
  .leaf)) (.node 5 6 1 1 (.node 1 3 1 1 .leaf .leaf) (.node 5 6 1 1 (.node 1 3 4 7 .leaf .leaf)
  (.node 5 3 2 1 (.node 6 1 1 1 (.node 6 4 1 1 (.node 1 3 3 5 .leaf .leaf) (.node 6 0 1 1 .leaf
  .leaf)) .leaf) (.node 5 0 4 1 (.node 1 3 1 1 (.node 6 4 1 1 .leaf (.node 6 0 1 1 .leaf .leaf))
  .leaf) (.node 5 2 4 1 (.node 6 4 1 1 .leaf (.node 6 0 1 1 .leaf .leaf)) (.node 5 4 3 1 (.node 6 4
  1 1 .leaf (.node 6 5 1 1 .leaf .leaf)) (.node 1 3 1 1 (.node 5 6 4 1 (.node 4 6 8 9 .leaf .leaf)
  (.node 0 3 1 2 (.node 5 2 15 2 .leaf (.node 6 1 1 1 (.node 5 0 10 1 .leaf (.node 4 3 1 1 (.node 5
  1 4 1 .leaf (.node 3 5 1 2 (.node 4 5 1 5 (.node 5 6 8 1 .leaf (.node 5 2 15 1 .leaf (.node 5 0 12
  1 .leaf (.node 5 1 5 1 .leaf (.node 6 4 1 1 .leaf .leaf))))) .leaf) .leaf)) .leaf)) .leaf))
  .leaf)) (.node 5 6 4 1 .leaf .leaf))))))))) (.node 3 1 1 1 .leaf .leaf)) (.node 3 1 1 1 .leaf
  (.node 6 4 1 1 .leaf .leaf))) (.node 3 1 1 1 .leaf .leaf)) (.node 6 4 1 1 (.node 1 4 1 1 .leaf
  .leaf) (.node 3 1 1 1 .leaf (.node 6 5 1 1 .leaf .leaf))))))) (.node 2 0 1 1 (.node 3 0 1 1 (.node
  4 1 1 1 .leaf .leaf) (.node 3 6 1 1 (.node 4 1 1 1 .leaf .leaf) (.node 1 3 1 1 (.node 4 3 1 1
  .leaf .leaf) .leaf))) (.node 3 6 1 1 (.node 1 3 1 1 (.node 2 6 1 1 .leaf .leaf) (.node 2 6 1 1
  .leaf .leaf)) (.node 5 1 1 1 (.node 6 1 1 1 (.node 3 1 1 1 .leaf (.node 4 3 1 1 (.node 5 2 1 1
  .leaf .leaf) .leaf)) .leaf) .leaf)))

set_option maxRecDepth 100000 in
theorem go7_5 :
    goR 16 323904 224 360 wt7 31680 part7_5 (cutL 3 5 1 1 3 (cutL 2 5 1 1 2 (cutL 6 3 1 1 6 (cutL 5
    1 1 1 1 (cutL 5 2 1 2 2 (cutL 4 2 1 1 4 (cutL 4 0 1 1 0 (cutL 6 0 1 1 6 root7)))))))) = true :=
    by
  decide +kernel

def part7_6 : Tree :=
  .node 2 0 1 1 (.node 5 0 1 1 (.node 6 4 1 1 (.node 0 1 1 1 (.node 1 3 3 4 .leaf .leaf) .leaf)
  (.node 6 2 1 1 (.node 1 3 3 4 .leaf .leaf) .leaf)) (.node 5 6 1 1 (.node 6 1 1 1 (.node 1 3 1 1
  (.node 4 3 1 1 (.node 6 4 3 4 (.node 5 4 1 1 .leaf .leaf) (.node 6 3 3 8 .leaf .leaf)) .leaf)
  (.node 4 1 1 1 .leaf .leaf)) .leaf) (.node 6 4 1 1 (.node 1 3 3 4 .leaf .leaf) (.node 6 2 1 1
  .leaf .leaf)))) (.node 6 2 1 1 (.node 3 1 4 3 .leaf .leaf) (.node 5 6 1 1 (.node 6 1 1 1 (.node 3
  1 4 3 .leaf (.node 6 4 1 2 (.node 5 4 1 1 .leaf .leaf) .leaf)) .leaf) (.node 6 4 1 1 (.node 1 3 3
  4 .leaf .leaf) (.node 6 0 1 1 .leaf .leaf))))

set_option maxRecDepth 100000 in
theorem go7_6 :
    goR 16 323904 224 360 wt7 31680 part7_6 (cutL 3 5 1 1 5 (cutL 2 5 1 1 2 (cutL 6 3 1 1 6 (cutL 5
    1 1 1 1 (cutL 5 2 1 2 2 (cutL 4 2 1 1 4 (cutL 4 0 1 1 0 (cutL 6 0 1 1 6 root7)))))))) = true :=
    by
  decide +kernel

def part7_7 : Tree :=
  .node 2 3 1 1 (.node 5 0 1 1 (.node 2 0 1 1 (.node 1 3 1 1 (.node 6 4 1 1 (.node 3 0 3 2 .leaf
  .leaf) (.node 0 1 1 1 (.node 6 1 1 1 .leaf .leaf) .leaf)) .leaf) (.node 6 2 1 1 .leaf (.node 6 4 1
  1 .leaf (.node 1 3 1 2 (.node 6 3 4 7 .leaf .leaf) .leaf)))) (.node 5 6 1 1 (.node 6 2 1 1 .leaf
  (.node 6 4 1 1 .leaf (.node 6 0 1 1 .leaf .leaf))) .leaf)) (.node 5 0 1 1 (.node 0 1 1 1 (.node 4
  6 4 3 .leaf .leaf) .leaf) .leaf)

set_option maxRecDepth 100000 in
theorem go7_7 :
    goR 16 323904 224 360 wt7 31680 part7_7 (cutL 2 5 1 1 5 (cutL 6 3 1 1 6 (cutL 5 1 1 1 1 (cutL 5
    2 1 2 2 (cutL 4 2 1 1 4 (cutL 4 0 1 1 0 (cutL 6 0 1 1 6 root7))))))) = true := by
  decide +kernel

def part7_8 : Tree :=
  .node 6 5 1 1 (.node 2 5 1 1 (.node 3 5 1 1 (.node 5 0 1 1 (.node 2 0 1 1 (.node 6 4 1 1 (.node 3
  4 1 1 .leaf .leaf) (.node 6 2 1 1 .leaf .leaf)) (.node 6 4 1 1 (.node 2 5 1 1 .leaf .leaf) (.node
  2 5 1 1 .leaf (.node 6 2 1 1 .leaf .leaf)))) (.node 4 5 1 2 (.node 2 0 1 1 (.node 3 5 1 1 (.node 0
  5 1 1 (.node 2 5 1 1 (.node 5 6 1 1 (.node 4 6 2 3 (.node 1 6 1 1 .leaf .leaf) (.node 4 1 2 3
  .leaf .leaf)) (.node 1 5 1 2 (.node 5 3 1 1 .leaf (.node 5 2 2 1 .leaf (.node 5 6 1 1 .leaf (.node
  0 5 1 3 (.node 5 4 3 1 (.node 6 4 1 1 .leaf .leaf) (.node 2 5 1 6 (.node 6 1 1 1 (.node 5 3 4 1
  .leaf (.node 6 5 1 5 (.node 5 1 3 1 .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf)))) (.node 6 4 1 1
  .leaf (.node 6 2 1 1 .leaf .leaf)))) (.node 6 4 1 1 .leaf .leaf)) (.node 6 4 1 1 .leaf .leaf))
  (.node 6 4 1 1 .leaf .leaf)) (.node 6 2 1 1 (.node 3 5 1 1 (.node 5 1 2 1 (.node 3 2 1 1 .leaf
  .leaf) (.node 3 2 1 1 .leaf (.node 3 1 1 1 (.node 5 0 17 3 .leaf (.node 3 4 1 1 .leaf (.node 3 0 3
  1 .leaf .leaf))) .leaf))) .leaf) (.node 3 5 1 1 (.node 0 5 1 1 (.node 5 6 5 2 (.node 6 1 1 1
  (.node 5 1 1 2 (.node 6 4 1 1 .leaf .leaf) .leaf) .leaf) (.node 5 1 2 1 (.node 6 1 1 4 (.node 6 4
  1 2 .leaf .leaf) (.node 4 6 7 3 .leaf .leaf)) (.node 2 5 1 5 (.node 5 3 7 2 .leaf (.node 5 0 6 1
  .leaf (.node 5 4 3 1 .leaf (.node 5 6 7 1 .leaf (.node 5 1 3 1 .leaf (.node 6 4 1 2 .leaf (.node 6
  0 1 2 .leaf .leaf))))))) .leaf))) (.node 6 4 1 1 .leaf .leaf)) (.node 6 4 1 1 .leaf .leaf))))
  (.node 6 4 1 1 (.node 2 0 1 1 .leaf (.node 3 2 1 1 .leaf .leaf)) (.node 2 0 1 1 (.node 6 5 1 1
  .leaf .leaf) (.node 6 2 1 1 .leaf (.node 6 5 1 1 .leaf .leaf)))))) (.node 2 0 1 1 (.node 6 4 1 1
  .leaf (.node 6 2 1 1 .leaf .leaf)) (.node 2 3 1 1 (.node 6 4 1 1 .leaf .leaf) (.node 6 4 1 1 .leaf
  (.node 6 2 1 1 .leaf .leaf))))) (.node 5 0 1 1 (.node 2 0 1 1 (.node 6 4 1 1 .leaf .leaf) (.node 2
  6 1 1 (.node 6 4 1 1 .leaf .leaf) .leaf)) (.node 6 4 1 1 (.node 5 3 1 1 .leaf .leaf) (.node 5 3 1
  1 (.node 6 2 1 1 .leaf .leaf) (.node 2 6 4 5 .leaf .leaf))))) (.node 2 0 1 1 (.node 6 1 1 1 (.node
  5 4 1 1 (.node 6 4 1 1 .leaf .leaf) .leaf) .leaf) (.node 2 5 1 1 (.node 6 4 1 1 (.node 5 4 1 1
  .leaf .leaf) (.node 0 6 3 7 .leaf .leaf)) (.node 6 2 1 1 .leaf .leaf)))

set_option maxRecDepth 100000 in
theorem go7_8 :
    goR 16 323904 224 360 wt7 31680 part7_8 (cutL 6 3 1 1 3 (cutL 5 1 1 1 1 (cutL 5 2 1 2 2 (cutL 4
    2 1 1 4 (cutL 4 0 1 1 0 (cutL 6 0 1 1 6 root7)))))) = true := by
  decide +kernel

def part7_9 : Tree :=
  .node 5 0 1 1 (.node 4 0 2 1 (.node 0 3 1 1 (.node 5 3 3 5 (.node 6 3 1 2 (.node 0 1 1 1 (.node 1
  2 1 1 (.node 4 3 2 5 (.node 1 3 4 11 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node
  4 5 2 1 (.node 5 1 1 1 (.node 6 3 1 2 (.node 1 2 1 1 (.node 3 4 3 1 .leaf (.node 3 0 5 2 .leaf
  (.node 6 1 1 1 (.node 5 3 3 10 (.node 1 3 4 11 .leaf .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf)
  (.node 6 4 1 2 .leaf (.node 3 6 2 1 .leaf (.node 1 2 1 1 (.node 0 2 1 1 (.node 5 1 1 1 (.node 4 6
  1 1 .leaf .leaf) .leaf) .leaf) .leaf))))) (.node 4 0 2 1 (.node 3 5 1 1 (.node 5 2 2 1 (.node 2 3
  1 1 (.node 0 1 1 1 .leaf .leaf) .leaf) (.node 5 1 1 1 (.node 0 3 5 6 .leaf .leaf) (.node 5 0 1 1
  .leaf (.node 5 6 1 1 .leaf (.node 5 1 2 1 .leaf (.node 6 5 1 2 (.node 5 4 13 3 .leaf (.node 5 0 2
  1 .leaf (.node 5 3 2 1 (.node 3 0 5 2 .leaf (.node 6 2 1 1 (.node 4 3 3 28 .leaf .leaf) .leaf))
  (.node 5 6 1 1 .leaf (.node 5 2 3 1 .leaf (.node 5 1 4 1 .leaf (.node 0 1 1 1 (.node 6 1 1 1
  (.node 5 4 31 2 .leaf (.node 5 3 2 1 .leaf (.node 2 3 1 1 (.node 5 6 17 2 .leaf (.node 5 0 15 2
  .leaf (.node 5 1 5 1 .leaf (.node 5 4 39 1 .leaf (.node 5 2 6 1 .leaf (.node 5 6 21 1 .leaf (.node
  5 0 21 1 .leaf .leaf))))))) .leaf))) .leaf) .leaf))))))) .leaf)))))) (.node 0 2 1 1 (.node 6 2 1 1
  (.node 1 2 1 1 (.node 2 3 1 1 (.node 4 2 1 1 (.node 0 1 1 1 (.node 6 1 1 1 (.node 5 1 7 3 .leaf
  (.node 6 5 2 9 (.node 0 5 1 4 (.node 4 1 3 1 (.node 5 2 4 3 .leaf .leaf) .leaf) .leaf) .leaf))
  .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node 3 0 5 3 .leaf .leaf))) (.node 5 3 4 3 (.node 6 4
  1 2 (.node 0 2 1 1 (.node 6 2 1 1 (.node 3 5 1 1 (.node 1 2 1 1 .leaf .leaf) (.node 2 3 1 1 (.node
  1 2 1 1 (.node 1 3 1 1 (.node 0 3 1 2 (.node 6 1 1 1 (.node 3 4 1 1 .leaf (.node 5 6 29 20 .leaf
  .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) (.node 5 3 1 1 .leaf .leaf)) (.node 5 3 1 1 .leaf
  .leaf)) (.node 3 5 1 1 (.node 5 2 2 1 (.node 5 2 5 29 .leaf .leaf) .leaf) (.node 6 2 1 1 (.node 2
  3 1 1 (.node 1 2 1 1 (.node 0 2 1 1 (.node 4 1 1 1 (.node 5 6 7 12 .leaf (.node 1 3 1 1 (.node 5 4
  7 6 .leaf (.node 0 3 1 4 (.node 5 2 1 3 .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf)
  .leaf))) (.node 6 4 1 2 (.node 5 1 1 1 (.node 2 3 3 1 .leaf .leaf) (.node 5 2 7 3 (.node 2 3 3 1
  .leaf .leaf) (.node 5 0 1 1 .leaf (.node 5 6 2 1 .leaf (.node 5 1 2 1 .leaf (.node 5 4 1 1 .leaf
  (.node 0 5 1 2 (.node 5 6 11 2 .leaf (.node 5 3 5 1 .leaf (.node 5 2 8 1 .leaf (.node 5 1 4 1
  .leaf (.node 0 5 1 6 (.node 2 3 1 1 (.node 6 3 3 2 (.node 1 2 3 1 (.node 5 4 2 1 .leaf (.node 5 6
  51 1 .leaf (.node 5 3 6 1 .leaf (.node 5 2 15 1 .leaf (.node 1 5 1 30 (.node 5 0 6 1 .leaf (.node
  5 6 54 1 .leaf (.node 5 4 2 1 .leaf (.node 5 3 9 1 .leaf (.node 5 2 18 1 .leaf (.node 5 1 30 1
  .leaf .leaf)))))) .leaf))))) .leaf) .leaf) .leaf) .leaf))))) .leaf))))))) (.node 5 2 9 4 (.node 2
  3 3 1 (.node 1 3 2 1 (.node 6 3 11 6 .leaf .leaf) .leaf) .leaf) (.node 5 1 1 1 (.node 1 3 2 1
  .leaf .leaf) (.node 5 6 1 1 (.node 6 3 11 6 .leaf .leaf) (.node 5 4 5 1 .leaf (.node 5 0 1 1 .leaf
  (.node 5 1 2 1 .leaf (.node 5 6 1 1 .leaf (.node 5 0 9 2 .leaf (.node 5 6 2 1 .leaf (.node 3 5 1 5
  (.node 5 2 11 1 .leaf (.node 5 1 4 1 .leaf (.node 6 1 1 1 (.node 5 4 13 2 .leaf (.node 5 0 11 1
  .leaf (.node 5 6 9 1 .leaf (.node 3 5 1 6 (.node 5 2 16 1 .leaf (.node 5 1 5 1 .leaf (.node 5 4 15
  1 .leaf (.node 5 0 14 1 .leaf (.node 5 6 11 1 .leaf .leaf))))) .leaf)))) .leaf))) (.node 2 3 1 2
  (.node 3 6 1 1 .leaf .leaf) .leaf))))))))))))))

set_option maxRecDepth 100000 in
theorem go7_9 :
    goR 16 323904 224 360 wt7 31680 part7_9 (cutL 1 4 1 2 1 (cutL 6 4 1 2 6 (cutL 4 2 1 1 2 (cutL 4
    0 1 1 0 (cutL 6 0 1 1 6 root7))))) = true := by
  decide +kernel

def part7_10 : Tree :=
  .node 5 1 1 1 (.node 6 1 1 1 (.node 1 2 1 1 (.node 3 4 1 1 (.node 5 2 1 1 .leaf .leaf) (.node 3 6
  1 1 .leaf (.node 0 2 1 1 .leaf .leaf))) (.node 1 3 1 1 (.node 3 4 1 1 .leaf (.node 5 3 3 4 .leaf
  .leaf)) .leaf)) (.node 6 5 1 1 (.node 3 4 1 1 (.node 5 2 1 1 .leaf .leaf) (.node 3 6 1 1 .leaf
  (.node 0 2 1 1 (.node 5 3 3 4 .leaf .leaf) .leaf))) (.node 0 2 1 1 (.node 2 3 1 1 (.node 6 2 1 1
  (.node 4 2 1 1 (.node 5 3 1 3 .leaf .leaf) .leaf) .leaf) .leaf) .leaf))) (.node 5 0 1 1 (.node 6 1
  1 1 (.node 3 4 1 1 (.node 2 1 1 1 .leaf .leaf) (.node 0 3 1 1 (.node 1 2 1 1 (.node 5 3 3 5 (.node
  6 3 1 3 .leaf .leaf) .leaf) .leaf) .leaf)) (.node 0 3 1 1 (.node 5 3 1 1 (.node 0 4 1 1 (.node 2 3
  1 1 (.node 6 3 1 2 (.node 3 4 1 1 .leaf (.node 3 1 3 1 .leaf .leaf)) .leaf) .leaf) .leaf) .leaf)
  .leaf)) (.node 3 5 1 1 (.node 5 2 2 1 (.node 6 1 1 1 (.node 1 3 1 1 (.node 2 3 1 1 (.node 3 4 3 2
  .leaf .leaf) .leaf) .leaf) (.node 3 2 1 1 .leaf (.node 0 3 1 1 (.node 3 4 3 2 .leaf .leaf)
  .leaf))) (.node 5 4 1 1 (.node 6 1 1 1 (.node 1 2 1 1 (.node 3 4 3 2 .leaf .leaf) .leaf) (.node 3
  4 3 2 .leaf .leaf)) (.node 6 1 1 1 (.node 5 0 1 1 (.node 1 4 1 1 .leaf .leaf) (.node 5 6 2 1
  (.node 1 3 1 1 .leaf .leaf) (.node 4 5 1 2 (.node 5 1 2 1 (.node 1 2 1 1 (.node 5 3 3 5 .leaf
  .leaf) .leaf) (.node 5 6 2 1 (.node 3 1 5 3 .leaf .leaf) (.node 5 0 2 1 (.node 3 1 5 3 .leaf
  .leaf) (.node 5 6 2 1 .leaf (.node 5 3 2 1 (.node 1 2 1 1 (.node 3 4 1 1 .leaf .leaf) .leaf)
  (.node 5 2 3 1 (.node 1 4 1 1 .leaf .leaf) (.node 5 4 4 1 (.node 1 3 1 1 .leaf .leaf) (.node 5 1 3
  1 (.node 1 4 1 1 (.node 3 0 4 3 .leaf .leaf) .leaf) (.node 3 4 1 1 (.node 5 0 4 1 .leaf (.node 5 6
  7 1 .leaf .leaf)) (.node 0 2 1 1 (.node 5 6 7 1 .leaf (.node 3 5 1 2 (.node 5 0 13 2 .leaf (.node
  5 2 4 1 .leaf .leaf)) .leaf)) .leaf)))))))))) (.node 1 3 1 1 .leaf .leaf)))) (.node 5 0 1 1 (.node
  3 6 5 3 .leaf .leaf) (.node 5 6 2 1 .leaf (.node 5 1 2 1 .leaf (.node 4 5 1 2 (.node 5 0 2 1 .leaf
  (.node 5 6 2 1 .leaf (.node 5 1 4 1 .leaf (.node 5 3 2 1 (.node 0 2 1 1 (.node 6 3 4 11 (.node 1 3
  1 4 .leaf .leaf) .leaf) .leaf) (.node 2 5 1 3 (.node 5 4 4 1 .leaf (.node 0 4 1 1 (.node 5 6 9 2
  .leaf (.node 1 5 1 7 (.node 5 3 2 1 .leaf (.node 2 3 1 1 (.node 5 0 15 2 .leaf (.node 5 4 5 1
  .leaf (.node 5 6 9 1 .leaf (.node 5 2 6 1 .leaf (.node 5 1 7 1 .leaf (.node 5 0 21 1 .leaf (.node
  5 3 3 1 .leaf (.node 5 4 5 1 .leaf (.node 5 6 12 1 .leaf (.node 5 2 5 1 .leaf (.node 5 1 9 1 .leaf
  .leaf))))))))))) .leaf)) .leaf)) .leaf)) (.node 3 2 1 1 .leaf .leaf)))))) .leaf))))))) (.node 6 1
  1 1 (.node 1 2 1 1 (.node 3 4 1 1 (.node 5 4 1 1 .leaf (.node 5 0 5 4 .leaf .leaf)) (.node 0 2 1 1
  (.node 3 6 3 1 .leaf (.node 3 0 1 1 .leaf .leaf)) .leaf)) (.node 3 4 1 1 .leaf (.node 3 1 4 3
  .leaf .leaf))) (.node 0 2 1 1 (.node 6 2 1 1 (.node 0 4 1 1 (.node 6 4 1 1 (.node 4 2 1 1 (.node 0
  2 1 1 (.node 1 2 1 2 (.node 5 2 1 1 (.node 2 3 1 1 (.node 4 3 1 2 (.node 3 6 9 2 .leaf (.node 1 3
  1 5 .leaf .leaf)) .leaf) .leaf) (.node 4 3 1 2 (.node 5 6 11 3 .leaf (.node 0 3 1 4 (.node 1 3 1 5
  (.node 5 4 3 1 .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) (.node 6 4 1
  1 .leaf .leaf)) (.node 0 4 1 1 (.node 3 6 2 1 .leaf .leaf) .leaf)))))

set_option maxRecDepth 100000 in
theorem go7_10 :
    goR 16 323904 224 360 wt7 31680 part7_10 (cutL 1 4 1 2 4 (cutL 6 4 1 2 6 (cutL 4 2 1 1 2 (cutL 4
    0 1 1 0 (cutL 6 0 1 1 6 root7))))) = true := by
  decide +kernel

def part7_11 : Tree :=
  .node 5 1 1 1 (.node 6 2 1 1 (.node 4 1 1 1 (.node 3 1 1 1 .leaf (.node 3 4 1 1 .leaf (.node 0 2 1
  1 (.node 3 5 4 3 .leaf .leaf) .leaf))) (.node 4 5 1 1 (.node 3 4 1 1 .leaf (.node 0 2 1 1 (.node 5
  2 1 1 .leaf .leaf) .leaf)) (.node 0 3 2 3 .leaf .leaf))) (.node 6 3 1 1 (.node 4 1 1 1 (.node 1 3
  1 1 (.node 5 3 3 4 .leaf .leaf) .leaf) (.node 4 5 1 1 (.node 5 3 3 4 .leaf .leaf) .leaf)) (.node 4
  1 1 1 .leaf .leaf))) (.node 6 2 1 1 (.node 5 0 1 1 (.node 4 1 1 1 (.node 0 1 1 1 (.node 1 2 1 1
  (.node 5 1 1 1 (.node 0 2 1 2 (.node 6 1 1 1 (.node 4 3 1 3 (.node 5 3 4 15 .leaf .leaf) .leaf)
  .leaf) .leaf) .leaf) .leaf) .leaf) (.node 3 4 1 1 .leaf .leaf)) (.node 5 6 1 1 (.node 4 1 1 1
  (.node 1 2 1 1 (.node 0 1 1 1 (.node 6 1 1 1 (.node 2 3 1 1 (.node 4 3 1 3 (.node 3 5 5 2 .leaf
  .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node 4 1 1 1 (.node 3 5 1 1 (.node 2 5 1 2
  (.node 5 6 1 1 .leaf (.node 0 5 1 1 (.node 4 5 1 2 (.node 5 6 1 1 .leaf (.node 4 5 1 1 (.node 1 5
  1 2 (.node 5 3 2 1 (.node 3 1 5 3 .leaf .leaf) (.node 5 0 2 1 .leaf (.node 5 6 5 1 .leaf (.node 5
  2 3 1 .leaf (.node 4 5 1 6 (.node 1 5 1 3 (.node 5 0 4 1 .leaf (.node 5 3 2 1 .leaf (.node 5 6 11
  2 .leaf (.node 5 4 7 1 .leaf (.node 5 2 4 1 .leaf .leaf))))) .leaf) .leaf))))) (.node 1 3 1 1
  .leaf .leaf)) .leaf)) .leaf) (.node 1 3 1 1 .leaf .leaf))) (.node 1 3 1 1 (.node 2 3 1 1 .leaf
  .leaf) .leaf)) (.node 1 2 1 1 (.node 0 1 1 1 (.node 2 3 1 1 (.node 4 3 1 3 (.node 0 2 1 1 (.node 3
  6 5 2 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.node 1 3 3 4 .leaf .leaf))) (.node 3 5 1 1 (.node
  5 2 2 1 .leaf (.node 0 2 1 1 (.node 5 4 7 2 .leaf (.node 4 3 1 2 (.node 5 1 5 1 .leaf (.node 5 6 4
  1 .leaf (.node 3 5 1 2 (.node 5 0 11 2 .leaf .leaf) .leaf))) (.node 5 1 5 1 .leaf (.node 5 6 4 1
  .leaf .leaf)))) .leaf)) (.node 3 4 1 1 .leaf .leaf))))) (.node 6 3 1 1 (.node 4 1 1 1 (.node 5 0 1
  1 (.node 0 1 1 1 .leaf .leaf) (.node 5 6 1 1 (.node 3 1 4 3 .leaf .leaf) (.node 5 2 1 1 .leaf
  (.node 3 5 1 1 (.node 5 1 2 1 .leaf (.node 0 1 1 1 (.node 6 1 1 1 (.node 5 2 2 1 .leaf (.node 5 4
  5 1 .leaf (.node 5 3 2 1 .leaf (.node 5 6 16 3 .leaf (.node 2 5 1 5 (.node 5 0 5 1 .leaf .leaf)
  .leaf))))) .leaf) .leaf)) (.node 1 3 3 4 .leaf .leaf))))) (.node 3 5 1 1 (.node 3 4 1 1 .leaf
  (.node 5 0 2 1 .leaf (.node 5 6 5 2 .leaf (.node 5 2 7 2 .leaf .leaf)))) .leaf)) (.node 4 1 1 1
  (.node 1 2 1 1 (.node 6 2 1 1 (.node 5 0 2 1 .leaf .leaf) .leaf) (.node 5 6 9 5 .leaf (.node 5 0 2
  1 .leaf (.node 3 5 2 5 .leaf .leaf)))) .leaf)))

set_option maxRecDepth 100000 in
theorem go7_11 :
    goR 16 323904 224 360 wt7 31680 part7_11 (cutL 6 4 1 2 4 (cutL 4 2 1 1 2 (cutL 4 0 1 1 0 (cutL 6
    0 1 1 6 root7)))) = true := by
  decide +kernel

end Shepp.Small.Fast
