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

private theorem vmDotB0_row30 : runDotBatchH 221 580 580 84 191 5 30 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB0_row35 : runDotBatchH 221 580 580 84 191 5 35 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB0_row40 : runDotBatchH 221 580 580 84 191 5 40 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
private theorem vmDotB0_row45 : runDotBatchH 221 580 580 84 191 5 45 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by decide +kernel
theorem vmDotB0_group30 : runDotBatchH 221 580 580 84 191 20 30 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true :=
  (Frontier580RowSplit.dot 221 580 580 84 191 10 10 30 pbM1 Frontier580Data5.vInt146 tabVM1Dist (Frontier580RowSplit.dot 221 580 580 84 191 5 5 30 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB0_row30 vmDotB0_row35) (Frontier580RowSplit.dot 221 580 580 84 191 5 5 40 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB0_row40 vmDotB0_row45))
private theorem vmvDotB0_row30 : runDotBatchH 287 580 146 191 269 5 30 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB0_row35 : runDotBatchH 287 580 146 191 269 5 35 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB0_row40 : runDotBatchH 287 580 146 191 269 5 40 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
private theorem vmvDotB0_row45 : runDotBatchH 287 580 146 191 269 5 45 pbVT1 tabVM1Dist tabVMV1Dist = true := by decide +kernel
theorem vmvDotB0_group30 : runDotBatchH 287 580 146 191 269 20 30 pbVT1 tabVM1Dist tabVMV1Dist = true :=
  (Frontier580RowSplit.dot 287 580 146 191 269 10 10 30 pbVT1 tabVM1Dist tabVMV1Dist (Frontier580RowSplit.dot 287 580 146 191 269 5 5 30 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB0_row30 vmvDotB0_row35) (Frontier580RowSplit.dot 287 580 146 191 269 5 5 40 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB0_row40 vmvDotB0_row45))
end DistinctVM1Dot_S0
