/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholQR1_S5` for `FrontierFwd5CholQR1`. -/
import FrontierFwd5CholQR1_S5_Guards_Core
namespace FrontierFwd5CholQR1_S5
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholQR1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
private theorem guardRows300 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 300 5 = true := by decide +kernel
private theorem guardRows305 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 305 5 = true := by decide +kernel
private theorem guardRows310 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 310 5 = true := by decide +kernel
private theorem guardRows315 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 315 5 = true := by decide +kernel
private theorem guardRows320 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 320 5 = true := by decide +kernel
private theorem guardRows325 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 325 5 = true := by decide +kernel
private theorem guardRows330 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 330 5 = true := by decide +kernel
private theorem guardRows335 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 335 5 = true := by decide +kernel
private theorem guardRows340 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 340 5 = true := by decide +kernel
private theorem guardRows345 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 345 5 = true := by decide +kernel
private theorem guardRows350 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 350 5 = true := by decide +kernel
private theorem guardRows355 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 355 5 = true := by decide +kernel
theorem guardGroup5 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 300 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 300 30 30 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 300 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 300 5 10 guardRows300 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 305 5 5 guardRows305 guardRows310)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 315 5 10 guardRows315 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 320 5 5 guardRows320 guardRows325))) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 330 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 330 5 10 guardRows330 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 335 5 5 guardRows335 guardRows340)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 345 5 10 guardRows345 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 350 5 5 guardRows350 guardRows355))))
end
end FrontierFwd5CholQR1_S5
