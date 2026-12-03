/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker packing of `tabM1Dist` and `vT146` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
import DistinctVM1Pack_S0_Rows0
import DistinctVM1Pack_S0_Rows30
import DistinctVM1Pack_S0_Rows58
import DistinctVM1Pack_S0_Rows88
namespace DistinctVM1Pack_S0
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem vmPackMB0 : runPackBatchH 221 580 125 58 0 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 30 28 0 tabM1Dist pbM1 vmPackMB0_group0 vmPackMB0_group30)
theorem vmPackMB1 : runPackBatchH 221 580 125 58 58 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 30 28 58 tabM1Dist pbM1 vmPackMB1_group58 vmPackMB1_group88)
theorem vmPackVB0 : runPackBatchH 287 146 84 58 0 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 30 28 0 vT146 pbVT1 vmPackVB0_group0 vmPackVB0_group30)
theorem vmPackVB1 : runPackBatchH 287 146 84 58 58 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 30 28 58 vT146 pbVT1 vmPackVB1_group58 vmPackVB1_group88)
end DistinctVM1Pack_S0
