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

private theorem vmPackMB5_row320 : runPackBatchH 221 580 125 5 320 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB5_row325 : runPackBatchH 221 580 125 5 325 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB5_row330 : runPackBatchH 221 580 125 5 330 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB5_row335 : runPackBatchH 221 580 125 5 335 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB5_row340 : runPackBatchH 221 580 125 5 340 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB5_row345 : runPackBatchH 221 580 125 3 345 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB5_group320 : runPackBatchH 221 580 125 28 320 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 13 320 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 320 tabM1Dist pbM1 vmPackMB5_row320 (Frontier580RowSplit.pack 221 580 125 5 5 325 tabM1Dist pbM1 vmPackMB5_row325 vmPackMB5_row330)) (Frontier580RowSplit.pack 221 580 125 5 8 335 tabM1Dist pbM1 vmPackMB5_row335 (Frontier580RowSplit.pack 221 580 125 5 3 340 tabM1Dist pbM1 vmPackMB5_row340 vmPackMB5_row345)))
private theorem vmPackVB5_row320 : runPackBatchH 287 146 84 5 320 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB5_row325 : runPackBatchH 287 146 84 5 325 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB5_row330 : runPackBatchH 287 146 84 5 330 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB5_row335 : runPackBatchH 287 146 84 5 335 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB5_row340 : runPackBatchH 287 146 84 5 340 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB5_row345 : runPackBatchH 287 146 84 3 345 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB5_group320 : runPackBatchH 287 146 84 28 320 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 13 320 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 320 vT146 pbVT1 vmPackVB5_row320 (Frontier580RowSplit.pack 287 146 84 5 5 325 vT146 pbVT1 vmPackVB5_row325 vmPackVB5_row330)) (Frontier580RowSplit.pack 287 146 84 5 8 335 vT146 pbVT1 vmPackVB5_row335 (Frontier580RowSplit.pack 287 146 84 5 3 340 vT146 pbVT1 vmPackVB5_row340 vmPackVB5_row345)))
end DistinctVM1Pack_S2
