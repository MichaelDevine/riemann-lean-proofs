/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker packing of `tabM1Dist` and `vT146` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
namespace DistinctVM1Pack_S1
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmPackMB3_row204 : runPackBatchH 221 580 125 5 204 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB3_row209 : runPackBatchH 221 580 125 5 209 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB3_row214 : runPackBatchH 221 580 125 5 214 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB3_row219 : runPackBatchH 221 580 125 5 219 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB3_row224 : runPackBatchH 221 580 125 5 224 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB3_row229 : runPackBatchH 221 580 125 3 229 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB3_group204 : runPackBatchH 221 580 125 28 204 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 13 204 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 204 tabM1Dist pbM1 vmPackMB3_row204 (Frontier580RowSplit.pack 221 580 125 5 5 209 tabM1Dist pbM1 vmPackMB3_row209 vmPackMB3_row214)) (Frontier580RowSplit.pack 221 580 125 5 8 219 tabM1Dist pbM1 vmPackMB3_row219 (Frontier580RowSplit.pack 221 580 125 5 3 224 tabM1Dist pbM1 vmPackMB3_row224 vmPackMB3_row229)))
private theorem vmPackVB3_row204 : runPackBatchH 287 146 84 5 204 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB3_row209 : runPackBatchH 287 146 84 5 209 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB3_row214 : runPackBatchH 287 146 84 5 214 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB3_row219 : runPackBatchH 287 146 84 5 219 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB3_row224 : runPackBatchH 287 146 84 5 224 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB3_row229 : runPackBatchH 287 146 84 3 229 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB3_group204 : runPackBatchH 287 146 84 28 204 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 13 204 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 204 vT146 pbVT1 vmPackVB3_row204 (Frontier580RowSplit.pack 287 146 84 5 5 209 vT146 pbVT1 vmPackVB3_row209 vmPackVB3_row214)) (Frontier580RowSplit.pack 287 146 84 5 8 219 vT146 pbVT1 vmPackVB3_row219 (Frontier580RowSplit.pack 287 146 84 5 3 224 vT146 pbVT1 vmPackVB3_row224 vmPackVB3_row229)))
end DistinctVM1Pack_S1
