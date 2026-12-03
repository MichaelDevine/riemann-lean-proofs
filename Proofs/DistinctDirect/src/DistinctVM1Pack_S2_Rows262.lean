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

private theorem vmPackMB4_row262 : runPackBatchH 221 580 125 5 262 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB4_row267 : runPackBatchH 221 580 125 5 267 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB4_row272 : runPackBatchH 221 580 125 5 272 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB4_row277 : runPackBatchH 221 580 125 5 277 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB4_row282 : runPackBatchH 221 580 125 5 282 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB4_row287 : runPackBatchH 221 580 125 3 287 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB4_group262 : runPackBatchH 221 580 125 28 262 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 13 262 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 262 tabM1Dist pbM1 vmPackMB4_row262 (Frontier580RowSplit.pack 221 580 125 5 5 267 tabM1Dist pbM1 vmPackMB4_row267 vmPackMB4_row272)) (Frontier580RowSplit.pack 221 580 125 5 8 277 tabM1Dist pbM1 vmPackMB4_row277 (Frontier580RowSplit.pack 221 580 125 5 3 282 tabM1Dist pbM1 vmPackMB4_row282 vmPackMB4_row287)))
private theorem vmPackVB4_row262 : runPackBatchH 287 146 84 5 262 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB4_row267 : runPackBatchH 287 146 84 5 267 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB4_row272 : runPackBatchH 287 146 84 5 272 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB4_row277 : runPackBatchH 287 146 84 5 277 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB4_row282 : runPackBatchH 287 146 84 5 282 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB4_row287 : runPackBatchH 287 146 84 3 287 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB4_group262 : runPackBatchH 287 146 84 28 262 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 13 262 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 262 vT146 pbVT1 vmPackVB4_row262 (Frontier580RowSplit.pack 287 146 84 5 5 267 vT146 pbVT1 vmPackVB4_row267 vmPackVB4_row272)) (Frontier580RowSplit.pack 287 146 84 5 8 277 vT146 pbVT1 vmPackVB4_row277 (Frontier580RowSplit.pack 287 146 84 5 3 282 vT146 pbVT1 vmPackVB4_row282 vmPackVB4_row287)))
end DistinctVM1Pack_S2
