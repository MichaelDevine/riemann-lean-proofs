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

private theorem vmPackMB5_row290 : runPackBatchH 221 580 125 5 290 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB5_row295 : runPackBatchH 221 580 125 5 295 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB5_row300 : runPackBatchH 221 580 125 5 300 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB5_row305 : runPackBatchH 221 580 125 5 305 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB5_row310 : runPackBatchH 221 580 125 5 310 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB5_row315 : runPackBatchH 221 580 125 5 315 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB5_group290 : runPackBatchH 221 580 125 30 290 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 15 290 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 290 tabM1Dist pbM1 vmPackMB5_row290 (Frontier580RowSplit.pack 221 580 125 5 5 295 tabM1Dist pbM1 vmPackMB5_row295 vmPackMB5_row300)) (Frontier580RowSplit.pack 221 580 125 5 10 305 tabM1Dist pbM1 vmPackMB5_row305 (Frontier580RowSplit.pack 221 580 125 5 5 310 tabM1Dist pbM1 vmPackMB5_row310 vmPackMB5_row315)))
private theorem vmPackVB5_row290 : runPackBatchH 287 146 84 5 290 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB5_row295 : runPackBatchH 287 146 84 5 295 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB5_row300 : runPackBatchH 287 146 84 5 300 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB5_row305 : runPackBatchH 287 146 84 5 305 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB5_row310 : runPackBatchH 287 146 84 5 310 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB5_row315 : runPackBatchH 287 146 84 5 315 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB5_group290 : runPackBatchH 287 146 84 30 290 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 15 290 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 290 vT146 pbVT1 vmPackVB5_row290 (Frontier580RowSplit.pack 287 146 84 5 5 295 vT146 pbVT1 vmPackVB5_row295 vmPackVB5_row300)) (Frontier580RowSplit.pack 287 146 84 5 10 305 vT146 pbVT1 vmPackVB5_row305 (Frontier580RowSplit.pack 287 146 84 5 5 310 vT146 pbVT1 vmPackVB5_row310 vmPackVB5_row315)))
end DistinctVM1Pack_S2
