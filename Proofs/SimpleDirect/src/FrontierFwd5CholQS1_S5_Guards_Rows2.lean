/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholQS1_S5` for `FrontierFwd5CholQS1`. -/
import FrontierFwd5CholQS1_S5_Guards_Core
namespace FrontierFwd5CholQS1_S5
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholQS1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
private theorem guardRows120 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 120 5 = true := by decide +kernel
private theorem guardRows125 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 125 5 = true := by decide +kernel
private theorem guardRows130 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 130 5 = true := by decide +kernel
private theorem guardRows135 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 135 5 = true := by decide +kernel
private theorem guardRows140 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 140 5 = true := by decide +kernel
private theorem guardRows145 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 145 5 = true := by decide +kernel
private theorem guardRows150 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 150 5 = true := by decide +kernel
private theorem guardRows155 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 155 5 = true := by decide +kernel
private theorem guardRows160 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 160 5 = true := by decide +kernel
private theorem guardRows165 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 165 5 = true := by decide +kernel
private theorem guardRows170 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 170 5 = true := by decide +kernel
private theorem guardRows175 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 175 5 = true := by decide +kernel
theorem guardGroup2 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 120 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 120 30 30 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 120 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 120 5 10 guardRows120 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 125 5 5 guardRows125 guardRows130)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 135 5 10 guardRows135 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 140 5 5 guardRows140 guardRows145))) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 150 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 150 5 10 guardRows150 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 155 5 5 guardRows155 guardRows160)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 165 5 10 guardRows165 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 170 5 5 guardRows170 guardRows175))))
end
end FrontierFwd5CholQS1_S5
