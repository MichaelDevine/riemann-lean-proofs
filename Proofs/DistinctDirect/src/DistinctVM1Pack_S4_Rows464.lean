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

private theorem vmPackMB8_row464 : runPackBatchH 221 580 125 5 464 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB8_row469 : runPackBatchH 221 580 125 5 469 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB8_row474 : runPackBatchH 221 580 125 5 474 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB8_row479 : runPackBatchH 221 580 125 5 479 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB8_row484 : runPackBatchH 221 580 125 5 484 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB8_row489 : runPackBatchH 221 580 125 5 489 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB8_group464 : runPackBatchH 221 580 125 30 464 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 15 464 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 464 tabM1Dist pbM1 vmPackMB8_row464 (Frontier580RowSplit.pack 221 580 125 5 5 469 tabM1Dist pbM1 vmPackMB8_row469 vmPackMB8_row474)) (Frontier580RowSplit.pack 221 580 125 5 10 479 tabM1Dist pbM1 vmPackMB8_row479 (Frontier580RowSplit.pack 221 580 125 5 5 484 tabM1Dist pbM1 vmPackMB8_row484 vmPackMB8_row489)))
private theorem vmPackVB8_row464 : runPackBatchH 287 146 84 5 464 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB8_row469 : runPackBatchH 287 146 84 5 469 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB8_row474 : runPackBatchH 287 146 84 5 474 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB8_row479 : runPackBatchH 287 146 84 5 479 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB8_row484 : runPackBatchH 287 146 84 5 484 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB8_row489 : runPackBatchH 287 146 84 5 489 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB8_group464 : runPackBatchH 287 146 84 30 464 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 15 464 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 464 vT146 pbVT1 vmPackVB8_row464 (Frontier580RowSplit.pack 287 146 84 5 5 469 vT146 pbVT1 vmPackVB8_row469 vmPackVB8_row474)) (Frontier580RowSplit.pack 287 146 84 5 10 479 vT146 pbVT1 vmPackVB8_row479 (Frontier580RowSplit.pack 287 146 84 5 5 484 vT146 pbVT1 vmPackVB8_row484 vmPackVB8_row489)))
end DistinctVM1Pack_S4
