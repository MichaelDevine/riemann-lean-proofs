/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker packing of `tabM1Dist` and `vT146` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
import DistinctVM1Pack_S1_Rows116
import DistinctVM1Pack_S1_Rows146
import DistinctVM1Pack_S1_Rows174
import DistinctVM1Pack_S1_Rows204
namespace DistinctVM1Pack_S1
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem vmPackMB2 : runPackBatchH 221 580 125 58 116 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 30 28 116 tabM1Dist pbM1 vmPackMB2_group116 vmPackMB2_group146)
theorem vmPackMB3 : runPackBatchH 221 580 125 58 174 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 30 28 174 tabM1Dist pbM1 vmPackMB3_group174 vmPackMB3_group204)
theorem vmPackVB2 : runPackBatchH 287 146 84 58 116 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 30 28 116 vT146 pbVT1 vmPackVB2_group116 vmPackVB2_group146)
theorem vmPackVB3 : runPackBatchH 287 146 84 58 174 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 30 28 174 vT146 pbVT1 vmPackVB3_group174 vmPackVB3_group204)
end DistinctVM1Pack_S1
