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
private theorem guardRows360 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 360 5 = true := by decide +kernel
private theorem guardRows365 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 365 5 = true := by decide +kernel
private theorem guardRows370 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 370 5 = true := by decide +kernel
private theorem guardRows375 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 375 5 = true := by decide +kernel
private theorem guardRows380 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 380 5 = true := by decide +kernel
private theorem guardRows385 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 385 5 = true := by decide +kernel
private theorem guardRows390 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 390 5 = true := by decide +kernel
private theorem guardRows395 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 395 5 = true := by decide +kernel
private theorem guardRows400 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 400 5 = true := by decide +kernel
private theorem guardRows405 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 405 5 = true := by decide +kernel
private theorem guardRows410 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 410 5 = true := by decide +kernel
private theorem guardRows415 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 415 5 = true := by decide +kernel
theorem guardGroup6 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 360 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 360 30 30 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 360 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 360 5 10 guardRows360 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 365 5 5 guardRows365 guardRows370)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 375 5 10 guardRows375 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 380 5 5 guardRows380 guardRows385))) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 390 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 390 5 10 guardRows390 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 395 5 5 guardRows395 guardRows400)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 405 5 10 guardRows405 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 410 5 5 guardRows410 guardRows415))))
end
end FrontierPricePositivity5
