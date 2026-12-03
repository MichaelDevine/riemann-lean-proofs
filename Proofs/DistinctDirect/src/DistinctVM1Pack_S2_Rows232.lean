/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker packing of `tabM1Dist` and `vT146` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
namespace DistinctVM1Pack_S2
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmPackMB4_row232 : runPackBatchH 221 580 125 5 232 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB4_row237 : runPackBatchH 221 580 125 5 237 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB4_row242 : runPackBatchH 221 580 125 5 242 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB4_row247 : runPackBatchH 221 580 125 5 247 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB4_row252 : runPackBatchH 221 580 125 5 252 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB4_row257 : runPackBatchH 221 580 125 5 257 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB4_group232 : runPackBatchH 221 580 125 30 232 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 15 232 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 232 tabM1Dist pbM1 vmPackMB4_row232 (Frontier580RowSplit.pack 221 580 125 5 5 237 tabM1Dist pbM1 vmPackMB4_row237 vmPackMB4_row242)) (Frontier580RowSplit.pack 221 580 125 5 10 247 tabM1Dist pbM1 vmPackMB4_row247 (Frontier580RowSplit.pack 221 580 125 5 5 252 tabM1Dist pbM1 vmPackMB4_row252 vmPackMB4_row257)))
private theorem vmPackVB4_row232 : runPackBatchH 287 146 84 5 232 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB4_row237 : runPackBatchH 287 146 84 5 237 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB4_row242 : runPackBatchH 287 146 84 5 242 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB4_row247 : runPackBatchH 287 146 84 5 247 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB4_row252 : runPackBatchH 287 146 84 5 252 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB4_row257 : runPackBatchH 287 146 84 5 257 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB4_group232 : runPackBatchH 287 146 84 30 232 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 15 232 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 232 vT146 pbVT1 vmPackVB4_row232 (Frontier580RowSplit.pack 287 146 84 5 5 237 vT146 pbVT1 vmPackVB4_row237 vmPackVB4_row242)) (Frontier580RowSplit.pack 287 146 84 5 10 247 vT146 pbVT1 vmPackVB4_row247 (Frontier580RowSplit.pack 287 146 84 5 5 252 vT146 pbVT1 vmPackVB4_row252 vmPackVB4_row257)))
end DistinctVM1Pack_S2
