/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kronecker packing shard `P0` (`batches 0, 1`) for `FrontierPriceVM5`. -/
import FrontierPriceVM5Data
namespace FrontierPriceVM5_P0
open Frontier580ProductHelper FrontierPriceTrial5 FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem pbM5Len : Nat.beq pbM5.length 580 = true := by decide +kernel
theorem pbVT5Len : Nat.beq pbVT5.length 580 = true := by decide +kernel
theorem vmPackMB0 : runPackBatchH 224 580 126 58 0 tabM5 pbM5 = true := by decide +kernel
theorem vmPackMB1 : runPackBatchH 224 580 126 58 58 tabM5 pbM5 = true := by decide +kernel
theorem vmPackVB0 : runPackBatchH 292 146 85 58 0 vT146 pbVT5 = true := by decide +kernel
theorem vmPackVB1 : runPackBatchH 292 146 85 58 58 vT146 pbVT5 = true := by decide +kernel
end FrontierPriceVM5_P0
