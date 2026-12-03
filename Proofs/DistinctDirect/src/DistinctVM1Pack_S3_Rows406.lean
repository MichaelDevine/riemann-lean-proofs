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

private theorem vmPackMB7_row406 : runPackBatchH 221 580 125 5 406 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB7_row411 : runPackBatchH 221 580 125 5 411 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB7_row416 : runPackBatchH 221 580 125 5 416 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB7_row421 : runPackBatchH 221 580 125 5 421 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB7_row426 : runPackBatchH 221 580 125 5 426 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB7_row431 : runPackBatchH 221 580 125 5 431 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB7_group406 : runPackBatchH 221 580 125 30 406 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 15 406 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 406 tabM1Dist pbM1 vmPackMB7_row406 (Frontier580RowSplit.pack 221 580 125 5 5 411 tabM1Dist pbM1 vmPackMB7_row411 vmPackMB7_row416)) (Frontier580RowSplit.pack 221 580 125 5 10 421 tabM1Dist pbM1 vmPackMB7_row421 (Frontier580RowSplit.pack 221 580 125 5 5 426 tabM1Dist pbM1 vmPackMB7_row426 vmPackMB7_row431)))
private theorem vmPackVB7_row406 : runPackBatchH 287 146 84 5 406 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB7_row411 : runPackBatchH 287 146 84 5 411 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB7_row416 : runPackBatchH 287 146 84 5 416 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB7_row421 : runPackBatchH 287 146 84 5 421 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB7_row426 : runPackBatchH 287 146 84 5 426 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB7_row431 : runPackBatchH 287 146 84 5 431 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB7_group406 : runPackBatchH 287 146 84 30 406 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 15 406 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 406 vT146 pbVT1 vmPackVB7_row406 (Frontier580RowSplit.pack 287 146 84 5 5 411 vT146 pbVT1 vmPackVB7_row411 vmPackVB7_row416)) (Frontier580RowSplit.pack 287 146 84 5 10 421 vT146 pbVT1 vmPackVB7_row421 (Frontier580RowSplit.pack 287 146 84 5 5 426 vT146 pbVT1 vmPackVB7_row426 vmPackVB7_row431)))
end DistinctVM1Pack_S3
