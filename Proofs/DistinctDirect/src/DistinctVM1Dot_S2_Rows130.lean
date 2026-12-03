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

private theorem vmDotB2_row130 : runDotBatchH 221 580 580 84 191 5 130 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB2_row135 : runDotBatchH 221 580 580 84 191 5 135 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB2_row140 : runDotBatchH 221 580 580 84 191 5 140 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB2_row145 : runDotBatchH 221 580 580 84 191 1 145 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
theorem vmDotB2_group130 : runDotBatchH 221 580 580 84 191 16 130 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true :=
  (Frontier580RowSplit.dot 221 580 580 84 191 10 6 130 pbM1 Frontier580Data5.vInt146 tabVM1Dist (Frontier580RowSplit.dot 221 580 580 84 191 5 5 130 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB2_row130 vmDotB2_row135) (Frontier580RowSplit.dot 221 580 580 84 191 5 1 140 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB2_row140 vmDotB2_row145))
private theorem vmvDotB2_row130 : runDotBatchH 287 580 146 191 269 5 130 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB2_row135 : runDotBatchH 287 580 146 191 269 5 135 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB2_row140 : runDotBatchH 287 580 146 191 269 5 140 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB2_row145 : runDotBatchH 287 580 146 191 269 1 145 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
theorem vmvDotB2_group130 : runDotBatchH 287 580 146 191 269 16 130 pbVT1 tabVM1Dist tabVMV1Dist = true :=
  (Frontier580RowSplit.dot 287 580 146 191 269 10 6 130 pbVT1 tabVM1Dist tabVMV1Dist (Frontier580RowSplit.dot 287 580 146 191 269 5 5 130 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB2_row130 vmvDotB2_row135) (Frontier580RowSplit.dot 287 580 146 191 269 5 1 140 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB2_row140 vmvDotB2_row145))
end DistinctVM1Dot_S2
