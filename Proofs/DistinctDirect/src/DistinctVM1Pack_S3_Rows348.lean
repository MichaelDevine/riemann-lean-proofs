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

private theorem vmPackMB6_row348 : runPackBatchH 221 580 125 5 348 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB6_row353 : runPackBatchH 221 580 125 5 353 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB6_row358 : runPackBatchH 221 580 125 5 358 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB6_row363 : runPackBatchH 221 580 125 5 363 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB6_row368 : runPackBatchH 221 580 125 5 368 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB6_row373 : runPackBatchH 221 580 125 5 373 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB6_group348 : runPackBatchH 221 580 125 30 348 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 15 348 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 348 tabM1Dist pbM1 vmPackMB6_row348 (Frontier580RowSplit.pack 221 580 125 5 5 353 tabM1Dist pbM1 vmPackMB6_row353 vmPackMB6_row358)) (Frontier580RowSplit.pack 221 580 125 5 10 363 tabM1Dist pbM1 vmPackMB6_row363 (Frontier580RowSplit.pack 221 580 125 5 5 368 tabM1Dist pbM1 vmPackMB6_row368 vmPackMB6_row373)))
private theorem vmPackVB6_row348 : runPackBatchH 287 146 84 5 348 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB6_row353 : runPackBatchH 287 146 84 5 353 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB6_row358 : runPackBatchH 287 146 84 5 358 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB6_row363 : runPackBatchH 287 146 84 5 363 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB6_row368 : runPackBatchH 287 146 84 5 368 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB6_row373 : runPackBatchH 287 146 84 5 373 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB6_group348 : runPackBatchH 287 146 84 30 348 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 15 348 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 348 vT146 pbVT1 vmPackVB6_row348 (Frontier580RowSplit.pack 287 146 84 5 5 353 vT146 pbVT1 vmPackVB6_row353 vmPackVB6_row358)) (Frontier580RowSplit.pack 287 146 84 5 10 363 vT146 pbVT1 vmPackVB6_row363 (Frontier580RowSplit.pack 287 146 84 5 5 368 vT146 pbVT1 vmPackVB6_row368 vmPackVB6_row373)))
end DistinctVM1Pack_S3
