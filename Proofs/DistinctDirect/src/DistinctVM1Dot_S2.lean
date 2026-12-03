/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker dot products for `tabVM1Dist` and `tabVMV1Dist` (`batch 2`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
import DistinctVM1Dot_S2_Rows100
import DistinctVM1Dot_S2_Rows130
namespace DistinctVM1Dot_S2
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem vmDotB2 : runDotBatchH 221 580 580 84 191 46 100 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true :=
  (Frontier580RowSplit.dot 221 580 580 84 191 30 16 100 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB2_group100 vmDotB2_group130)
theorem vmvDotB2 : runDotBatchH 287 580 146 191 269 46 100 pbVT1 tabVM1Dist tabVMV1Dist = true :=
  (Frontier580RowSplit.dot 287 580 146 191 269 30 16 100 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB2_group100 vmvDotB2_group130)
end DistinctVM1Dot_S2
