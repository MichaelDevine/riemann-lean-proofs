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

private theorem vmPackMB0_row0 : runPackBatchH 221 580 125 5 0 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB0_row5 : runPackBatchH 221 580 125 5 5 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB0_row10 : runPackBatchH 221 580 125 5 10 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB0_row15 : runPackBatchH 221 580 125 5 15 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB0_row20 : runPackBatchH 221 580 125 5 20 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB0_row25 : runPackBatchH 221 580 125 5 25 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB0_group0 : runPackBatchH 221 580 125 30 0 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 15 0 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 0 tabM1Dist pbM1 vmPackMB0_row0 (Frontier580RowSplit.pack 221 580 125 5 5 5 tabM1Dist pbM1 vmPackMB0_row5 vmPackMB0_row10)) (Frontier580RowSplit.pack 221 580 125 5 10 15 tabM1Dist pbM1 vmPackMB0_row15 (Frontier580RowSplit.pack 221 580 125 5 5 20 tabM1Dist pbM1 vmPackMB0_row20 vmPackMB0_row25)))
private theorem vmPackVB0_row0 : runPackBatchH 287 146 84 5 0 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB0_row5 : runPackBatchH 287 146 84 5 5 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB0_row10 : runPackBatchH 287 146 84 5 10 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB0_row15 : runPackBatchH 287 146 84 5 15 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB0_row20 : runPackBatchH 287 146 84 5 20 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB0_row25 : runPackBatchH 287 146 84 5 25 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB0_group0 : runPackBatchH 287 146 84 30 0 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 15 0 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 0 vT146 pbVT1 vmPackVB0_row0 (Frontier580RowSplit.pack 287 146 84 5 5 5 vT146 pbVT1 vmPackVB0_row5 vmPackVB0_row10)) (Frontier580RowSplit.pack 287 146 84 5 10 15 vT146 pbVT1 vmPackVB0_row15 (Frontier580RowSplit.pack 287 146 84 5 5 20 vT146 pbVT1 vmPackVB0_row20 vmPackVB0_row25)))
end DistinctVM1Pack_S0
