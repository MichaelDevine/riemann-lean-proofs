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
private theorem guardRows240 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 240 5 = true := by decide +kernel
private theorem guardRows245 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 245 5 = true := by decide +kernel
private theorem guardRows250 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 250 5 = true := by decide +kernel
private theorem guardRows255 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 255 5 = true := by decide +kernel
private theorem guardRows260 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 260 5 = true := by decide +kernel
private theorem guardRows265 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 265 5 = true := by decide +kernel
private theorem guardRows270 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 270 5 = true := by decide +kernel
private theorem guardRows275 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 275 5 = true := by decide +kernel
private theorem guardRows280 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 280 5 = true := by decide +kernel
private theorem guardRows285 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 285 5 = true := by decide +kernel
private theorem guardRows290 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 290 5 = true := by decide +kernel
private theorem guardRows295 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 295 5 = true := by decide +kernel
theorem guardGroup4 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 240 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 240 30 30 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 240 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 240 5 10 guardRows240 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 245 5 5 guardRows245 guardRows250)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 255 5 10 guardRows255 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 260 5 5 guardRows260 guardRows265))) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 270 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 270 5 10 guardRows270 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 275 5 5 guardRows275 guardRows280)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 285 5 10 guardRows285 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 290 5 5 guardRows290 guardRows295))))
end
end FrontierFwd5CholQR1_S5
