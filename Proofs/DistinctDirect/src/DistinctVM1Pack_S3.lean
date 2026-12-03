/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker packing of `tabM1Dist` and `vT146` (`batches 6, 7`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
import DistinctVM1Pack_S3_Rows348
import DistinctVM1Pack_S3_Rows378
import DistinctVM1Pack_S3_Rows406
import DistinctVM1Pack_S3_Rows436
namespace DistinctVM1Pack_S3
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem vmPackMB6 : runPackBatchH 221 580 125 58 348 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 30 28 348 tabM1Dist pbM1 vmPackMB6_group348 vmPackMB6_group378)
theorem vmPackMB7 : runPackBatchH 221 580 125 58 406 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 30 28 406 tabM1Dist pbM1 vmPackMB7_group406 vmPackMB7_group436)
theorem vmPackVB6 : runPackBatchH 287 146 84 58 348 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 30 28 348 vT146 pbVT1 vmPackVB6_group348 vmPackVB6_group378)
theorem vmPackVB7 : runPackBatchH 287 146 84 58 406 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 30 28 406 vT146 pbVT1 vmPackVB7_group406 vmPackVB7_group436)
end DistinctVM1Pack_S3
