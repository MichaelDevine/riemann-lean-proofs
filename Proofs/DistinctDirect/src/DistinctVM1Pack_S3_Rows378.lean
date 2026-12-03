/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker packing of `tabM1Dist` and `vT146` (`batches 6, 7`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
namespace DistinctVM1Pack_S3
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmPackMB6_row378 : runPackBatchH 221 580 125 5 378 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB6_row383 : runPackBatchH 221 580 125 5 383 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB6_row388 : runPackBatchH 221 580 125 5 388 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB6_row393 : runPackBatchH 221 580 125 5 393 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB6_row398 : runPackBatchH 221 580 125 5 398 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB6_row403 : runPackBatchH 221 580 125 3 403 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB6_group378 : runPackBatchH 221 580 125 28 378 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 13 378 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 378 tabM1Dist pbM1 vmPackMB6_row378 (Frontier580RowSplit.pack 221 580 125 5 5 383 tabM1Dist pbM1 vmPackMB6_row383 vmPackMB6_row388)) (Frontier580RowSplit.pack 221 580 125 5 8 393 tabM1Dist pbM1 vmPackMB6_row393 (Frontier580RowSplit.pack 221 580 125 5 3 398 tabM1Dist pbM1 vmPackMB6_row398 vmPackMB6_row403)))
private theorem vmPackVB6_row378 : runPackBatchH 287 146 84 5 378 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB6_row383 : runPackBatchH 287 146 84 5 383 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB6_row388 : runPackBatchH 287 146 84 5 388 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB6_row393 : runPackBatchH 287 146 84 5 393 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB6_row398 : runPackBatchH 287 146 84 5 398 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB6_row403 : runPackBatchH 287 146 84 3 403 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB6_group378 : runPackBatchH 287 146 84 28 378 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 13 378 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 378 vT146 pbVT1 vmPackVB6_row378 (Frontier580RowSplit.pack 287 146 84 5 5 383 vT146 pbVT1 vmPackVB6_row383 vmPackVB6_row388)) (Frontier580RowSplit.pack 287 146 84 5 8 393 vT146 pbVT1 vmPackVB6_row393 (Frontier580RowSplit.pack 287 146 84 5 3 398 vT146 pbVT1 vmPackVB6_row398 vmPackVB6_row403)))
end DistinctVM1Pack_S3
