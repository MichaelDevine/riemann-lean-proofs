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

private theorem vmPackMB2_row146 : runPackBatchH 221 580 125 5 146 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB2_row151 : runPackBatchH 221 580 125 5 151 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB2_row156 : runPackBatchH 221 580 125 5 156 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB2_row161 : runPackBatchH 221 580 125 5 161 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB2_row166 : runPackBatchH 221 580 125 5 166 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB2_row171 : runPackBatchH 221 580 125 3 171 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB2_group146 : runPackBatchH 221 580 125 28 146 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 13 146 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 146 tabM1Dist pbM1 vmPackMB2_row146 (Frontier580RowSplit.pack 221 580 125 5 5 151 tabM1Dist pbM1 vmPackMB2_row151 vmPackMB2_row156)) (Frontier580RowSplit.pack 221 580 125 5 8 161 tabM1Dist pbM1 vmPackMB2_row161 (Frontier580RowSplit.pack 221 580 125 5 3 166 tabM1Dist pbM1 vmPackMB2_row166 vmPackMB2_row171)))
private theorem vmPackVB2_row146 : runPackBatchH 287 146 84 5 146 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB2_row151 : runPackBatchH 287 146 84 5 151 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB2_row156 : runPackBatchH 287 146 84 5 156 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB2_row161 : runPackBatchH 287 146 84 5 161 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB2_row166 : runPackBatchH 287 146 84 5 166 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB2_row171 : runPackBatchH 287 146 84 3 171 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB2_group146 : runPackBatchH 287 146 84 28 146 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 13 146 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 146 vT146 pbVT1 vmPackVB2_row146 (Frontier580RowSplit.pack 287 146 84 5 5 151 vT146 pbVT1 vmPackVB2_row151 vmPackVB2_row156)) (Frontier580RowSplit.pack 287 146 84 5 8 161 vT146 pbVT1 vmPackVB2_row161 (Frontier580RowSplit.pack 287 146 84 5 3 166 vT146 pbVT1 vmPackVB2_row166 vmPackVB2_row171)))
end DistinctVM1Pack_S1
