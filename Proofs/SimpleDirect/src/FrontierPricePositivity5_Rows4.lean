/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Strict positive-definiteness of `tabM5 / denom5` via `2^174` integer Cholesky Gram repair. -/
import FrontierPricePositivity5_Core
namespace FrontierPricePositivity5
open Frontier580Finite5 Frontier580ProductHelper FrontierPriceTrial5 FrontierPriceGram5
open Frontier318Finite (rationalTable toReal massList rowSurplus guards_of_tests)
open Frontier318Product (All)
open Frontier318Linear (row item)
open FortyBoxArray (read)
open BigOperators

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
private theorem guardRows240 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 240 5 = true := by decide +kernel
private theorem guardRows245 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 245 5 = true := by decide +kernel
private theorem guardRows250 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 250 5 = true := by decide +kernel
private theorem guardRows255 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 255 5 = true := by decide +kernel
private theorem guardRows260 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 260 5 = true := by decide +kernel
private theorem guardRows265 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 265 5 = true := by decide +kernel
private theorem guardRows270 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 270 5 = true := by decide +kernel
private theorem guardRows275 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 275 5 = true := by decide +kernel
private theorem guardRows280 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 280 5 = true := by decide +kernel
private theorem guardRows285 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 285 5 = true := by decide +kernel
private theorem guardRows290 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 290 5 = true := by decide +kernel
private theorem guardRows295 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 295 5 = true := by decide +kernel
theorem guardGroup4 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 240 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 240 30 30 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 240 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 240 5 10 guardRows240 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 245 5 5 guardRows245 guardRows250)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 255 5 10 guardRows255 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 260 5 5 guardRows260 guardRows265))) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 270 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 270 5 10 guardRows270 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 275 5 5 guardRows275 guardRows280)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 285 5 10 guardRows285 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 290 5 5 guardRows290 guardRows295))))
end
end FrontierPricePositivity5
