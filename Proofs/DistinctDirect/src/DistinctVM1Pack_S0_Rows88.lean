/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker packing of `tabM1Dist` and `vT146` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
namespace DistinctVM1Pack_S0
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmPackMB1_row88 : runPackBatchH 221 580 125 5 88 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB1_row93 : runPackBatchH 221 580 125 5 93 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB1_row98 : runPackBatchH 221 580 125 5 98 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB1_row103 : runPackBatchH 221 580 125 5 103 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB1_row108 : runPackBatchH 221 580 125 5 108 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB1_row113 : runPackBatchH 221 580 125 3 113 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB1_group88 : runPackBatchH 221 580 125 28 88 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 13 88 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 88 tabM1Dist pbM1 vmPackMB1_row88 (Frontier580RowSplit.pack 221 580 125 5 5 93 tabM1Dist pbM1 vmPackMB1_row93 vmPackMB1_row98)) (Frontier580RowSplit.pack 221 580 125 5 8 103 tabM1Dist pbM1 vmPackMB1_row103 (Frontier580RowSplit.pack 221 580 125 5 3 108 tabM1Dist pbM1 vmPackMB1_row108 vmPackMB1_row113)))
private theorem vmPackVB1_row88 : runPackBatchH 287 146 84 5 88 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB1_row93 : runPackBatchH 287 146 84 5 93 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB1_row98 : runPackBatchH 287 146 84 5 98 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB1_row103 : runPackBatchH 287 146 84 5 103 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB1_row108 : runPackBatchH 287 146 84 5 108 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB1_row113 : runPackBatchH 287 146 84 3 113 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB1_group88 : runPackBatchH 287 146 84 28 88 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 13 88 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 88 vT146 pbVT1 vmPackVB1_row88 (Frontier580RowSplit.pack 287 146 84 5 5 93 vT146 pbVT1 vmPackVB1_row93 vmPackVB1_row98)) (Frontier580RowSplit.pack 287 146 84 5 8 103 vT146 pbVT1 vmPackVB1_row103 (Frontier580RowSplit.pack 287 146 84 5 3 108 vT146 pbVT1 vmPackVB1_row108 vmPackVB1_row113)))
end DistinctVM1Pack_S0
