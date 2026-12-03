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

private theorem vmPackMB0_row30 : runPackBatchH 221 580 125 5 30 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB0_row35 : runPackBatchH 221 580 125 5 35 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB0_row40 : runPackBatchH 221 580 125 5 40 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB0_row45 : runPackBatchH 221 580 125 5 45 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB0_row50 : runPackBatchH 221 580 125 5 50 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB0_row55 : runPackBatchH 221 580 125 3 55 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB0_group30 : runPackBatchH 221 580 125 28 30 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 13 30 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 30 tabM1Dist pbM1 vmPackMB0_row30 (Frontier580RowSplit.pack 221 580 125 5 5 35 tabM1Dist pbM1 vmPackMB0_row35 vmPackMB0_row40)) (Frontier580RowSplit.pack 221 580 125 5 8 45 tabM1Dist pbM1 vmPackMB0_row45 (Frontier580RowSplit.pack 221 580 125 5 3 50 tabM1Dist pbM1 vmPackMB0_row50 vmPackMB0_row55)))
private theorem vmPackVB0_row30 : runPackBatchH 287 146 84 5 30 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB0_row35 : runPackBatchH 287 146 84 5 35 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB0_row40 : runPackBatchH 287 146 84 5 40 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB0_row45 : runPackBatchH 287 146 84 5 45 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB0_row50 : runPackBatchH 287 146 84 5 50 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB0_row55 : runPackBatchH 287 146 84 3 55 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB0_group30 : runPackBatchH 287 146 84 28 30 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 13 30 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 30 vT146 pbVT1 vmPackVB0_row30 (Frontier580RowSplit.pack 287 146 84 5 5 35 vT146 pbVT1 vmPackVB0_row35 vmPackVB0_row40)) (Frontier580RowSplit.pack 287 146 84 5 8 45 vT146 pbVT1 vmPackVB0_row45 (Frontier580RowSplit.pack 287 146 84 5 3 50 vT146 pbVT1 vmPackVB0_row50 vmPackVB0_row55)))
end DistinctVM1Pack_S0
