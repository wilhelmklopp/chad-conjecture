import Shepp.Small.CertificateSeven1
import Shepp.Small.CertificateSeven2
import Shepp.Small.CertificateSeven3

/-!
# The certificate for seven magnitudes, put together
-/

namespace Shepp.Small.Fast

def tree7 : Tree :=
  .node 6 0 1 1 (.node 4 0 1 1 (.node 2 0 1 1 part7_0 (.node 5 2 1 2 part7_1 part7_2)) (.node 4 2 1
  1 (.node 5 2 1 2 part7_3 (.node 5 1 1 1 part7_4 (.node 6 3 1 1 (.node 2 5 1 1 (.node 3 5 1 1
  part7_5 part7_6) part7_7) part7_8))) (.node 6 4 1 2 (.node 1 4 1 2 part7_9 part7_10) part7_11)))
  (.node 6 2 1 1 (.node 4 2 1 1 part7_12 (.node 0 4 1 2 (.node 4 1 2 1 (.node 5 1 1 1 part7_13
  (.node 6 4 1 1 part7_14 part7_15)) part7_16) (.node 4 1 1 1 part7_17 part7_18))) (.node 6 4 1 1
  (.node 0 4 1 2 (.node 1 4 1 2 (.node 2 4 1 2 part7_19 part7_20) (.node 6 1 1 1 part7_21 part7_22))
  (.node 6 1 1 1 part7_23 (.node 6 0 1 1 part7_24 part7_25))) (.node 6 1 2 1 (.node 4 1 1 1 part7_26
  part7_27) (.node 6 0 2 1 (.node 6 3 1 1 (.node 4 0 1 1 part7_28 part7_29) part7_30) (.node 6 3 2 1
  (.node 0 3 1 1 part7_31 part7_32) part7_33)))))

theorem corners_seven : tree7.cornersLt 7 = true := by decide +kernel

theorem go_seven : goR 16 323904 224 360 wt7 31680 tree7 root7 = true :=
  goR_node (by decide +kernel) (goR_node (by decide +kernel) (goR_node (by decide +kernel) go7_0
  (goR_node (by decide +kernel) go7_1 go7_2)) (goR_node (by decide +kernel) (goR_node
  (by decide +kernel) go7_3 (goR_node (by decide +kernel) go7_4 (goR_node (by decide +kernel)
  (goR_node (by decide +kernel) (goR_node (by decide +kernel) go7_5 go7_6) go7_7) go7_8))) (goR_node
  (by decide +kernel) (goR_node (by decide +kernel) go7_9 go7_10) go7_11))) (goR_node
  (by decide +kernel) (goR_node (by decide +kernel) go7_12 (goR_node (by decide +kernel) (goR_node
  (by decide +kernel) (goR_node (by decide +kernel) go7_13 (goR_node (by decide +kernel) go7_14
  go7_15)) go7_16) (goR_node (by decide +kernel) go7_17 go7_18))) (goR_node (by decide +kernel)
  (goR_node (by decide +kernel) (goR_node (by decide +kernel) (goR_node (by decide +kernel) go7_19
  go7_20) (goR_node (by decide +kernel) go7_21 go7_22)) (goR_node (by decide +kernel) go7_23
  (goR_node (by decide +kernel) go7_24 go7_25))) (goR_node (by decide +kernel) (goR_node
  (by decide +kernel) go7_26 go7_27) (goR_node (by decide +kernel) (goR_node (by decide +kernel)
  (goR_node (by decide +kernel) go7_28 go7_29) go7_30) (goR_node (by decide +kernel) (goR_node
  (by decide +kernel) go7_31 go7_32) go7_33)))))

end Shepp.Small.Fast
