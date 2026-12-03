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

private theorem vmPackMB3_row174 : runPackBatchH 221 580 125 5 174 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB3_row179 : runPackBatchH 221 580 125 5 179 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB3_row184 : runPackBatchH 221 580 125 5 184 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB3_row189 : runPackBatchH 221 580 125 5 189 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB3_row194 : runPackBatchH 221 580 125 5 194 tabM1Dist pbM1 = true := by decide +kernel
private theorem vmPackMB3_row199 : runPackBatchH 221 580 125 5 199 tabM1Dist pbM1 = true := by decide +kernel
theorem vmPackMB3_group174 : runPackBatchH 221 580 125 30 174 tabM1Dist pbM1 = true :=
  (Frontier580RowSplit.pack 221 580 125 15 15 174 tabM1Dist pbM1 (Frontier580RowSplit.pack 221 580 125 5 10 174 tabM1Dist pbM1 vmPackMB3_row174 (Frontier580RowSplit.pack 221 580 125 5 5 179 tabM1Dist pbM1 vmPackMB3_row179 vmPackMB3_row184)) (Frontier580RowSplit.pack 221 580 125 5 10 189 tabM1Dist pbM1 vmPackMB3_row189 (Frontier580RowSplit.pack 221 580 125 5 5 194 tabM1Dist pbM1 vmPackMB3_row194 vmPackMB3_row199)))
private theorem vmPackVB3_row174 : runPackBatchH 287 146 84 5 174 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB3_row179 : runPackBatchH 287 146 84 5 179 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB3_row184 : runPackBatchH 287 146 84 5 184 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB3_row189 : runPackBatchH 287 146 84 5 189 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB3_row194 : runPackBatchH 287 146 84 5 194 vT146 pbVT1 = true := by decide +kernel
private theorem vmPackVB3_row199 : runPackBatchH 287 146 84 5 199 vT146 pbVT1 = true := by decide +kernel
theorem vmPackVB3_group174 : runPackBatchH 287 146 84 30 174 vT146 pbVT1 = true :=
  (Frontier580RowSplit.pack 287 146 84 15 15 174 vT146 pbVT1 (Frontier580RowSplit.pack 287 146 84 5 10 174 vT146 pbVT1 vmPackVB3_row174 (Frontier580RowSplit.pack 287 146 84 5 5 179 vT146 pbVT1 vmPackVB3_row179 vmPackVB3_row184)) (Frontier580RowSplit.pack 287 146 84 5 10 189 vT146 pbVT1 vmPackVB3_row189 (Frontier580RowSplit.pack 287 146 84 5 5 194 vT146 pbVT1 vmPackVB3_row194 vmPackVB3_row199)))
end DistinctVM1Pack_S1
