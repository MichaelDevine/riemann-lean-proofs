/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker dot products for `tabVM1Dist` and `tabVMV1Dist` (`batch 0`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
import DistinctVM1Dot_S0_Rows0
import DistinctVM1Dot_S0_Rows30
namespace DistinctVM1Dot_S0
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem vmDotB0 : runDotBatchH 221 580 580 84 191 50 0 pbM1 Frontier580Data5.vInt146 tabVM1Dist = true :=
  (Frontier580RowSplit.dot 221 580 580 84 191 30 20 0 pbM1 Frontier580Data5.vInt146 tabVM1Dist vmDotB0_group0 vmDotB0_group30)
theorem vmvDotB0 : runDotBatchH 287 580 146 191 269 50 0 pbVT1 tabVM1Dist tabVMV1Dist = true :=
  (Frontier580RowSplit.dot 287 580 146 191 269 30 20 0 pbVT1 tabVM1Dist tabVMV1Dist vmvDotB0_group0 vmvDotB0_group30)
end DistinctVM1Dot_S0
