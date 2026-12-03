/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker packing of `tabM1Dist` and `vT146` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
import DistinctVM1Pack_S2_Rows232
import DistinctVM1Pack_S2_Rows262
import DistinctVM1Pack_S2_Rows290
import DistinctVM1Pack_S2_Rows320
namespace DistinctVM1Pack_S2
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem vmPackMB4 : runPackBatchH 221 580 125 58 232 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 30 28 232 tabM1Dist pbM1 vmPackMB4_group232 vmPackMB4_group262)
theorem vmPackMB5 : runPackBatchH 221 580 125 58 290 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 30 28 290 tabM1Dist pbM1 vmPackMB5_group290 vmPackMB5_group320)
theorem vmPackVB4 : runPackBatchH 287 146 84 58 232 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 30 28 232 vT146 pbVT1 vmPackVB4_group232 vmPackVB4_group262)
theorem vmPackVB5 : runPackBatchH 287 146 84 58 290 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 30 28 290 vT146 pbVT1 vmPackVB5_group290 vmPackVB5_group320)
end DistinctVM1Pack_S2
