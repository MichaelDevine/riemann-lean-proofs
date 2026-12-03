/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker dot products for `tabVM1Dist` and `tabVMV1Dist` (`batch 0`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
namespace DistinctVM1Dot_S0
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmDotB0_row0 : runDotBatchH 221 580 580 84 191 5 0 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB0_row5 : runDotBatchH 221 580 580 84 191 5 5 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB0_row10 : runDotBatchH 221 580 580 84 191 5 10 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB0_row15 : runDotBatchH 221 580 580 84 191 5 15 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB0_row20 : runDotBatchH 221 580 580 84 191 5 20 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB0_row25 : runDotBatchH 221 580 580 84 191 5 25 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
theorem vmDotB0_group0 : runDotBatchH 221 580 580 84 191 30 0 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true :=
  (Frontier580RowSplit.dot 221 580 580 84 191 15 15 0 pbM1 Frontier580Data5.vInt146 tabVM1Dist (Frontier580RowSplit.dot 221 580 580 84 191 5 10 0 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB0_row0 (Frontier580RowSplit.dot 221 580 580 84 191 5 5 5 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB0_row5 vmDotB0_row10)) (Frontier580RowSplit.dot 221 580 580 84 191 5 10 15 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB0_row15 (Frontier580RowSplit.dot 221 580 580 84 191 5 5 20 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB0_row20 vmDotB0_row25)))
private theorem vmvDotB0_row0 : runDotBatchH 287 580 146 191 269 5 0 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB0_row5 : runDotBatchH 287 580 146 191 269 5 5 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB0_row10 : runDotBatchH 287 580 146 191 269 5 10 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB0_row15 : runDotBatchH 287 580 146 191 269 5 15 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB0_row20 : runDotBatchH 287 580 146 191 269 5 20 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB0_row25 : runDotBatchH 287 580 146 191 269 5 25 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
theorem vmvDotB0_group0 : runDotBatchH 287 580 146 191 269 30 0 pbVT1 tabVM1Dist tabVMV1Dist = true :=
  (Frontier580RowSplit.dot 287 580 146 191 269 15 15 0 pbVT1 tabVM1Dist tabVMV1Dist (Frontier580RowSplit.dot 287 580 146 191 269 5 10 0 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB0_row0 (Frontier580RowSplit.dot 287 580 146 191 269 5 5 5 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB0_row5 vmvDotB0_row10)) (Frontier580RowSplit.dot 287 580 146 191 269 5 10 15 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB0_row15 (Frontier580RowSplit.dot 287 580 146 191 269 5 5 20 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB0_row20 vmvDotB0_row25)))
end DistinctVM1Dot_S0
