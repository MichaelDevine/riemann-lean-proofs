/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kronecker packing shard `P3` (`batches 6, 7`) for `FrontierPriceVM5`. -/
import FrontierPriceVM5Data
namespace FrontierPriceVM5_P3
open Frontier580ProductHelper FrontierPriceTrial5 FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem vmPackMB6 : runPackBatchH 224 580 126 58 348 tabM5 pbM5 = true := by decide +kernel
theorem vmPackMB7 : runPackBatchH 224 580 126 58 406 tabM5 pbM5 = true := by decide +kernel
theorem vmPackVB6 : runPackBatchH 292 146 85 58 348 vT146 pbVT5 = true := by decide +kernel
theorem vmPackVB7 : runPackBatchH 292 146 85 58 406 vT146 pbVT5 = true := by decide +kernel
end FrontierPriceVM5_P3
