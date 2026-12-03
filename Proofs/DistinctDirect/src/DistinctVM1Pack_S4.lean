/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker packing of `tabM1Dist` and `vT146` (`batches 8, 9`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
import DistinctVM1Pack_S4_Rows464
import DistinctVM1Pack_S4_Rows494
import DistinctVM1Pack_S4_Rows522
import DistinctVM1Pack_S4_Rows552
namespace DistinctVM1Pack_S4
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem vmPackMB8 : runPackBatchH 221 580 125 58 464 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 30 28 464 tabM1Dist pbM1 vmPackMB8_group464 vmPackMB8_group494)
theorem vmPackMB9 : runPackBatchH 221 580 125 58 522 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 30 28 522 tabM1Dist pbM1 vmPackMB9_group522 vmPackMB9_group552)
theorem vmPackVB8 : runPackBatchH 287 146 84 58 464 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 30 28 464 vT146 pbVT1 vmPackVB8_group464 vmPackVB8_group494)
theorem vmPackVB9 : runPackBatchH 287 146 84 58 522 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 30 28 522 vT146 pbVT1 vmPackVB9_group522 vmPackVB9_group552)
end DistinctVM1Pack_S4
