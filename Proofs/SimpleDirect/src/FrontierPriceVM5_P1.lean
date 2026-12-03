/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kronecker packing shard `P1` (`batches 2, 3`) for `FrontierPriceVM5`. -/
import FrontierPriceVM5Data
namespace FrontierPriceVM5_P1
open Frontier580ProductHelper FrontierPriceTrial5 FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem vmPackMB2 : runPackBatchH 224 580 126 58 116 tabM5 pbM5 = true := by decide +kernel
theorem vmPackMB3 : runPackBatchH 224 580 126 58 174 tabM5 pbM5 = true := by decide +kernel
theorem vmPackVB2 : runPackBatchH 292 146 85 58 116 vT146 pbVT5 = true := by decide +kernel
theorem vmPackVB3 : runPackBatchH 292 146 85 58 174 vT146 pbVT5 = true := by decide +kernel
end FrontierPriceVM5_P1
