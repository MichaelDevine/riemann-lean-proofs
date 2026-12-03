/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kronecker packing shard `P4` (`batches 8, 9`) for `FrontierPriceVM5`. -/
import FrontierPriceVM5Data
namespace FrontierPriceVM5_P4
open Frontier580ProductHelper FrontierPriceTrial5 FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem vmPackMB8 : runPackBatchH 224 580 126 58 464 tabM5 pbM5 = true := by decide +kernel
theorem vmPackMB9 : runPackBatchH 224 580 126 58 522 tabM5 pbM5 = true := by decide +kernel
theorem vmPackVB8 : runPackBatchH 292 146 85 58 464 vT146 pbVT5 = true := by decide +kernel
theorem vmPackVB9 : runPackBatchH 292 146 85 58 522 vT146 pbVT5 = true := by decide +kernel
end FrontierPriceVM5_P4
