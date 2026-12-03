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

private theorem vmDotB1_row50 : runDotBatchH 221 580 580 84 191 5 50 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB1_row55 : runDotBatchH 221 580 580 84 191 5 55 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB1_row60 : runDotBatchH 221 580 580 84 191 5 60 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB1_row65 : runDotBatchH 221 580 580 84 191 5 65 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB1_row70 : runDotBatchH 221 580 580 84 191 5 70 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB1_row75 : runDotBatchH 221 580 580 84 191 5 75 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
theorem vmDotB1_group50 : runDotBatchH 221 580 580 84 191 30 50 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true :=
  (Frontier580RowSplit.dot 221 580 580 84 191 15 15 50 pbM1 Frontier580Data5.vInt146 tabVM1Dist (Frontier580RowSplit.dot 221 580 580 84 191 5 10 50 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB1_row50 (Frontier580RowSplit.dot 221 580 580 84 191 5 5 55 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB1_row55 vmDotB1_row60)) (Frontier580RowSplit.dot 221 580 580 84 191 5 10 65 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB1_row65 (Frontier580RowSplit.dot 221 580 580 84 191 5 5 70 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB1_row70 vmDotB1_row75)))
private theorem vmvDotB1_row50 : runDotBatchH 287 580 146 191 269 5 50 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB1_row55 : runDotBatchH 287 580 146 191 269 5 55 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB1_row60 : runDotBatchH 287 580 146 191 269 5 60 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB1_row65 : runDotBatchH 287 580 146 191 269 5 65 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB1_row70 : runDotBatchH 287 580 146 191 269 5 70 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB1_row75 : runDotBatchH 287 580 146 191 269 5 75 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
theorem vmvDotB1_group50 : runDotBatchH 287 580 146 191 269 30 50 pbVT1 tabVM1Dist tabVMV1Dist = true :=
  (Frontier580RowSplit.dot 287 580 146 191 269 15 15 50 pbVT1 tabVM1Dist tabVMV1Dist (Frontier580RowSplit.dot 287 580 146 191 269 5 10 50 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB1_row50 (Frontier580RowSplit.dot 287 580 146 191 269 5 5 55 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB1_row55 vmvDotB1_row60)) (Frontier580RowSplit.dot 287 580 146 191 269 5 10 65 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB1_row65 (Frontier580RowSplit.dot 287 580 146 191 269 5 5 70 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB1_row70 vmvDotB1_row75)))
end DistinctVM1Dot_S1
