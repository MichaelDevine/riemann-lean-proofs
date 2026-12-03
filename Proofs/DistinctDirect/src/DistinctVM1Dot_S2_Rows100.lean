/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker dot products for `tabVM1Dist` and `tabVMV1Dist` (`batch 2`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
namespace DistinctVM1Dot_S2
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmDotB2_row100 : runDotBatchH 221 580 580 84 191 5 100 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB2_row105 : runDotBatchH 221 580 580 84 191 5 105 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB2_row110 : runDotBatchH 221 580 580 84 191 5 110 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB2_row115 : runDotBatchH 221 580 580 84 191 5 115 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB2_row120 : runDotBatchH 221 580 580 84 191 5 120 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB2_row125 : runDotBatchH 221 580 580 84 191 5 125 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
theorem vmDotB2_group100 : runDotBatchH 221 580 580 84 191 30 100 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true :=
  (Frontier580RowSplit.dot 221 580 580 84 191 15 15 100 pbM1 Frontier580Data5.vInt146 tabVM1Dist (Frontier580RowSplit.dot 221 580 580 84 191 5 10 100 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB2_row100 (Frontier580RowSplit.dot 221 580 580 84 191 5 5 105 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB2_row105 vmDotB2_row110)) (Frontier580RowSplit.dot 221 580 580 84 191 5 10 115 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB2_row115 (Frontier580RowSplit.dot 221 580 580 84 191 5 5 120 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB2_row120 vmDotB2_row125)))
private theorem vmvDotB2_row100 : runDotBatchH 287 580 146 191 269 5 100 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB2_row105 : runDotBatchH 287 580 146 191 269 5 105 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB2_row110 : runDotBatchH 287 580 146 191 269 5 110 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB2_row115 : runDotBatchH 287 580 146 191 269 5 115 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB2_row120 : runDotBatchH 287 580 146 191 269 5 120 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB2_row125 : runDotBatchH 287 580 146 191 269 5 125 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
theorem vmvDotB2_group100 : runDotBatchH 287 580 146 191 269 30 100 pbVT1 tabVM1Dist tabVMV1Dist = true :=
  (Frontier580RowSplit.dot 287 580 146 191 269 15 15 100 pbVT1 tabVM1Dist tabVMV1Dist (Frontier580RowSplit.dot 287 580 146 191 269 5 10 100 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB2_row100 (Frontier580RowSplit.dot 287 580 146 191 269 5 5 105 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB2_row105 vmvDotB2_row110)) (Frontier580RowSplit.dot 287 580 146 191 269 5 10 115 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB2_row115 (Frontier580RowSplit.dot 287 580 146 191 269 5 5 120 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB2_row120 vmvDotB2_row125)))
end DistinctVM1Dot_S2
