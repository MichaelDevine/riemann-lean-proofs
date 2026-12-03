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

private theorem vmPackMB7_row436 : runPackBatchH 221 580 125 5 436 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB7_row441 : runPackBatchH 221 580 125 5 441 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB7_row446 : runPackBatchH 221 580 125 5 446 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB7_row451 : runPackBatchH 221 580 125 5 451 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB7_row456 : runPackBatchH 221 580 125 5 456 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB7_row461 : runPackBatchH 221 580 125 3 461 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB7_group436 : runPackBatchH 221 580 125 28 436 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 13 436 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 436 tabM1Dist pbM1 vmPackMB7_row436 (Frontier580RowSplit.pack 221 580 125 5 5 441 tabM1Dist pbM1 vmPackMB7_row441 vmPackMB7_row446)) (Frontier580RowSplit.pack 221 580 125 5 8 451 tabM1Dist pbM1 vmPackMB7_row451 (Frontier580RowSplit.pack 221 580 125 5 3 456 tabM1Dist pbM1 vmPackMB7_row456 vmPackMB7_row461)))
private theorem vmPackVB7_row436 : runPackBatchH 287 146 84 5 436 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB7_row441 : runPackBatchH 287 146 84 5 441 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB7_row446 : runPackBatchH 287 146 84 5 446 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB7_row451 : runPackBatchH 287 146 84 5 451 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB7_row456 : runPackBatchH 287 146 84 5 456 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB7_row461 : runPackBatchH 287 146 84 3 461 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB7_group436 : runPackBatchH 287 146 84 28 436 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 13 436 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 436 vT146 pbVT1 vmPackVB7_row436 (Frontier580RowSplit.pack 287 146 84 5 5 441 vT146 pbVT1 vmPackVB7_row441 vmPackVB7_row446)) (Frontier580RowSplit.pack 287 146 84 5 8 451 vT146 pbVT1 vmPackVB7_row451 (Frontier580RowSplit.pack 287 146 84 5 3 456 vT146 pbVT1 vmPackVB7_row456 vmPackVB7_row461)))
end DistinctVM1Pack_S3
