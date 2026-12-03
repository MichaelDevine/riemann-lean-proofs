/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker dot products for `tabVM1Dist` and `tabVMV1Dist` (`batch 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
namespace DistinctVM1Dot_S1
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmDotB1_row80 : runDotBatchH 221 580 580 84 191 5 80 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB1_row85 : runDotBatchH 221 580 580 84 191 5 85 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB1_row90 : runDotBatchH 221 580 580 84 191 5 90 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB1_row95 : runDotBatchH 221 580 580 84 191 5 95 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
theorem vmDotB1_group80 : runDotBatchH 221 580 580 84 191 20 80 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true :=
  (Frontier580RowSplit.dot 221 580 580 84 191 10 10 80 pbM1 Frontier580Data5.vInt146 tabVM1Dist (Frontier580RowSplit.dot 221 580 580 84 191 5 5 80 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB1_row80 vmDotB1_row85) (Frontier580RowSplit.dot 221 580 580 84 191 5 5 90 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB1_row90 vmDotB1_row95))
private theorem vmvDotB1_row80 : runDotBatchH 287 580 146 191 269 5 80 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB1_row85 : runDotBatchH 287 580 146 191 269 5 85 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB1_row90 : runDotBatchH 287 580 146 191 269 5 90 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB1_row95 : runDotBatchH 287 580 146 191 269 5 95 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
theorem vmvDotB1_group80 : runDotBatchH 287 580 146 191 269 20 80 pbVT1 tabVM1Dist tabVMV1Dist = true :=
  (Frontier580RowSplit.dot 287 580 146 191 269 10 10 80 pbVT1 tabVM1Dist tabVMV1Dist (Frontier580RowSplit.dot 287 580 146 191 269 5 5 80 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB1_row80 vmvDotB1_row85) (Frontier580RowSplit.dot 287 580 146 191 269 5 5 90 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB1_row90 vmvDotB1_row95))
end DistinctVM1Dot_S1
