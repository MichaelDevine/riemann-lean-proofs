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
private theorem guardRows180 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 180 5 = true := by decide +kernel
private theorem guardRows185 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 185 5 = true := by decide +kernel
private theorem guardRows190 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 190 5 = true := by decide +kernel
private theorem guardRows195 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 195 5 = true := by decide +kernel
private theorem guardRows200 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 200 5 = true := by decide +kernel
private theorem guardRows205 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 205 5 = true := by decide +kernel
private theorem guardRows210 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 210 5 = true := by decide +kernel
private theorem guardRows215 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 215 5 = true := by decide +kernel
private theorem guardRows220 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 220 5 = true := by decide +kernel
private theorem guardRows225 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 225 5 = true := by decide +kernel
private theorem guardRows230 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 230 5 = true := by decide +kernel
private theorem guardRows235 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 235 5 = true := by decide +kernel
theorem guardGroup3 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 180 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 180 30 30 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 180 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 180 5 10 guardRows180 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 185 5 5 guardRows185 guardRows190)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 195 5 10 guardRows195 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 200 5 5 guardRows200 guardRows205))) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 210 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 210 5 10 guardRows210 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 215 5 5 guardRows215 guardRows220)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 225 5 10 guardRows225 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 230 5 5 guardRows230 guardRows235))))
end
end FrontierFwd5CholQR1_S5
