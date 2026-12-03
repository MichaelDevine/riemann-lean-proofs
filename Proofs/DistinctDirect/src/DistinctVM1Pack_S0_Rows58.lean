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

private theorem vmPackMB1_row58 : runPackBatchH 221 580 125 5 58 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB1_row63 : runPackBatchH 221 580 125 5 63 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB1_row68 : runPackBatchH 221 580 125 5 68 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB1_row73 : runPackBatchH 221 580 125 5 73 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB1_row78 : runPackBatchH 221 580 125 5 78 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB1_row83 : runPackBatchH 221 580 125 5 83 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB1_group58 : runPackBatchH 221 580 125 30 58 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 15 58 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 58 tabM1Dist pbM1 vmPackMB1_row58 (Frontier580RowSplit.pack 221 580 125 5 5 63 tabM1Dist pbM1 vmPackMB1_row63 vmPackMB1_row68)) (Frontier580RowSplit.pack 221 580 125 5 10 73 tabM1Dist pbM1 vmPackMB1_row73 (Frontier580RowSplit.pack 221 580 125 5 5 78 tabM1Dist pbM1 vmPackMB1_row78 vmPackMB1_row83)))
private theorem vmPackVB1_row58 : runPackBatchH 287 146 84 5 58 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB1_row63 : runPackBatchH 287 146 84 5 63 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB1_row68 : runPackBatchH 287 146 84 5 68 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB1_row73 : runPackBatchH 287 146 84 5 73 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB1_row78 : runPackBatchH 287 146 84 5 78 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB1_row83 : runPackBatchH 287 146 84 5 83 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB1_group58 : runPackBatchH 287 146 84 30 58 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 15 58 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 58 vT146 pbVT1 vmPackVB1_row58 (Frontier580RowSplit.pack 287 146 84 5 5 63 vT146 pbVT1 vmPackVB1_row63 vmPackVB1_row68)) (Frontier580RowSplit.pack 287 146 84 5 10 73 vT146 pbVT1 vmPackVB1_row73 (Frontier580RowSplit.pack 287 146 84 5 5 78 vT146 pbVT1 vmPackVB1_row78 vmPackVB1_row83)))
end DistinctVM1Pack_S0
