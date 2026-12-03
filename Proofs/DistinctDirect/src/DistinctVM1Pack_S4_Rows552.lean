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

private theorem vmPackMB9_row552 : runPackBatchH 221 580 125 5 552 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB9_row557 : runPackBatchH 221 580 125 5 557 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB9_row562 : runPackBatchH 221 580 125 5 562 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB9_row567 : runPackBatchH 221 580 125 5 567 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB9_row572 : runPackBatchH 221 580 125 5 572 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB9_row577 : runPackBatchH 221 580 125 3 577 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB9_group552 : runPackBatchH 221 580 125 28 552 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 13 552 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 552 tabM1Dist pbM1 vmPackMB9_row552 (Frontier580RowSplit.pack 221 580 125 5 5 557 tabM1Dist pbM1 vmPackMB9_row557 vmPackMB9_row562)) (Frontier580RowSplit.pack 221 580 125 5 8 567 tabM1Dist pbM1 vmPackMB9_row567 (Frontier580RowSplit.pack 221 580 125 5 3 572 tabM1Dist pbM1 vmPackMB9_row572 vmPackMB9_row577)))
private theorem vmPackVB9_row552 : runPackBatchH 287 146 84 5 552 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB9_row557 : runPackBatchH 287 146 84 5 557 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB9_row562 : runPackBatchH 287 146 84 5 562 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB9_row567 : runPackBatchH 287 146 84 5 567 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB9_row572 : runPackBatchH 287 146 84 5 572 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB9_row577 : runPackBatchH 287 146 84 3 577 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB9_group552 : runPackBatchH 287 146 84 28 552 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 13 552 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 552 vT146 pbVT1 vmPackVB9_row552 (Frontier580RowSplit.pack 287 146 84 5 5 557 vT146 pbVT1 vmPackVB9_row557 vmPackVB9_row562)) (Frontier580RowSplit.pack 287 146 84 5 8 567 vT146 pbVT1 vmPackVB9_row567 (Frontier580RowSplit.pack 287 146 84 5 3 572 vT146 pbVT1 vmPackVB9_row572 vmPackVB9_row577)))
end DistinctVM1Pack_S4
