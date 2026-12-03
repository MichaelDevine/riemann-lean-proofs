/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker dot products for `tabVM1Dist` and `tabVMV1Dist` (`batch 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
import DistinctVM1Dot_S1_Rows50
import DistinctVM1Dot_S1_Rows80
namespace DistinctVM1Dot_S1
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem vmDotB1 : runDotBatchH 221 580 580 84 191 50 50 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true :=
  (Frontier580RowSplit.dot 221 580 580 84 191 30 20 50 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB1_group50 vmDotB1_group80)
theorem vmvDotB1 : runDotBatchH 287 580 146 191 269 50 50 pbVT1 tabVM1Dist tabVMV1Dist = true :=
  (Frontier580RowSplit.dot 287 580 146 191 269 30 20 50 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB1_group50 vmvDotB1_group80)
end DistinctVM1Dot_S1
