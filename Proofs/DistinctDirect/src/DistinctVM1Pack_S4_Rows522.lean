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

private theorem vmPackMB9_row522 : runPackBatchH 221 580 125 5 522 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB9_row527 : runPackBatchH 221 580 125 5 527 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB9_row532 : runPackBatchH 221 580 125 5 532 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB9_row537 : runPackBatchH 221 580 125 5 537 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB9_row542 : runPackBatchH 221 580 125 5 542 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB9_row547 : runPackBatchH 221 580 125 5 547 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB9_group522 : runPackBatchH 221 580 125 30 522 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 15 522 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 522 tabM1Dist pbM1 vmPackMB9_row522 (Frontier580RowSplit.pack 221 580 125 5 5 527 tabM1Dist pbM1 vmPackMB9_row527 vmPackMB9_row532)) (Frontier580RowSplit.pack 221 580 125 5 10 537 tabM1Dist pbM1 vmPackMB9_row537 (Frontier580RowSplit.pack 221 580 125 5 5 542 tabM1Dist pbM1 vmPackMB9_row542 vmPackMB9_row547)))
private theorem vmPackVB9_row522 : runPackBatchH 287 146 84 5 522 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB9_row527 : runPackBatchH 287 146 84 5 527 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB9_row532 : runPackBatchH 287 146 84 5 532 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB9_row537 : runPackBatchH 287 146 84 5 537 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB9_row542 : runPackBatchH 287 146 84 5 542 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB9_row547 : runPackBatchH 287 146 84 5 547 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB9_group522 : runPackBatchH 287 146 84 30 522 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 15 522 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 522 vT146 pbVT1 vmPackVB9_row522 (Frontier580RowSplit.pack 287 146 84 5 5 527 vT146 pbVT1 vmPackVB9_row527 vmPackVB9_row532)) (Frontier580RowSplit.pack 287 146 84 5 10 537 vT146 pbVT1 vmPackVB9_row537 (Frontier580RowSplit.pack 287 146 84 5 5 542 vT146 pbVT1 vmPackVB9_row542 vmPackVB9_row547)))
end DistinctVM1Pack_S4
