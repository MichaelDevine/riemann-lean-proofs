/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker packing of `tabM1Dist` and `vT146` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctTrialKMP5
import DistinctVM1Data
namespace DistinctVM1Pack_S1
open Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmPackMB2_row116 : runPackBatchH 221 580 125 5 116 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB2_row121 : runPackBatchH 221 580 125 5 121 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB2_row126 : runPackBatchH 221 580 125 5 126 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB2_row131 : runPackBatchH 221 580 125 5 131 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB2_row136 : runPackBatchH 221 580 125 5 136 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB2_row141 : runPackBatchH 221 580 125 5 141 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB2_group116 : runPackBatchH 221 580 125 30 116 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 15 116 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 116 tabM1Dist pbM1 vmPackMB2_row116 (Frontier580RowSplit.pack 221 580 125 5 5 121 tabM1Dist pbM1 vmPackMB2_row121 vmPackMB2_row126)) (Frontier580RowSplit.pack 221 580 125 5 10 131 tabM1Dist pbM1 vmPackMB2_row131 (Frontier580RowSplit.pack 221 580 125 5 5 136 tabM1Dist pbM1 vmPackMB2_row136 vmPackMB2_row141)))
private theorem vmPackVB2_row116 : runPackBatchH 287 146 84 5 116 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB2_row121 : runPackBatchH 287 146 84 5 121 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB2_row126 : runPackBatchH 287 146 84 5 126 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB2_row131 : runPackBatchH 287 146 84 5 131 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB2_row136 : runPackBatchH 287 146 84 5 136 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB2_row141 : runPackBatchH 287 146 84 5 141 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB2_group116 : runPackBatchH 287 146 84 30 116 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 15 116 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 116 vT146 pbVT1 vmPackVB2_row116 (Frontier580RowSplit.pack 287 146 84 5 5 121 vT146 pbVT1 vmPackVB2_row121 vmPackVB2_row126)) (Frontier580RowSplit.pack 287 146 84 5 10 131 vT146 pbVT1 vmPackVB2_row131 (Frontier580RowSplit.pack 287 146 84 5 5 136 vT146 pbVT1 vmPackVB2_row136 vmPackVB2_row141)))
end DistinctVM1Pack_S1
