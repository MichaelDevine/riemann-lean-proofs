/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker packing of `tabM1Dist` and `vT146` (`batches 8, 9`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
namespace DistinctVM1Pack_S4
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmPackMB8_row494 : runPackBatchH 221 580 125 5 494 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB8_row499 : runPackBatchH 221 580 125 5 499 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB8_row504 : runPackBatchH 221 580 125 5 504 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB8_row509 : runPackBatchH 221 580 125 5 509 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB8_row514 : runPackBatchH 221 580 125 5 514 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB8_row519 : runPackBatchH 221 580 125 3 519 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB8_group494 : runPackBatchH 221 580 125 28 494 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 13 494 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 494 tabM1Dist pbM1 vmPackMB8_row494 (Frontier580RowSplit.pack 221 580 125 5 5 499 tabM1Dist pbM1 vmPackMB8_row499 vmPackMB8_row504)) (Frontier580RowSplit.pack 221 580 125 5 8 509 tabM1Dist pbM1 vmPackMB8_row509 (Frontier580RowSplit.pack 221 580 125 5 3 514 tabM1Dist pbM1 vmPackMB8_row514 vmPackMB8_row519)))
private theorem vmPackVB8_row494 : runPackBatchH 287 146 84 5 494 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB8_row499 : runPackBatchH 287 146 84 5 499 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB8_row504 : runPackBatchH 287 146 84 5 504 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB8_row509 : runPackBatchH 287 146 84 5 509 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB8_row514 : runPackBatchH 287 146 84 5 514 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB8_row519 : runPackBatchH 287 146 84 3 519 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB8_group494 : runPackBatchH 287 146 84 28 494 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 13 494 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 494 vT146 pbVT1 vmPackVB8_row494 (Frontier580RowSplit.pack 287 146 84 5 5 499 vT146 pbVT1 vmPackVB8_row499 vmPackVB8_row504)) (Frontier580RowSplit.pack 287 146 84 5 8 509 vT146 pbVT1 vmPackVB8_row509 (Frontier580RowSplit.pack 287 146 84 5 3 514 vT146 pbVT1 vmPackVB8_row514 vmPackVB8_row519)))
end DistinctVM1Pack_S4
