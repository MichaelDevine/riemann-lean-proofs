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
private theorem guardRows300 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 300 5 = true := by decide +kernel
private theorem guardRows305 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 305 5 = true := by decide +kernel
private theorem guardRows310 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 310 5 = true := by decide +kernel
private theorem guardRows315 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 315 5 = true := by decide +kernel
private theorem guardRows320 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 320 5 = true := by decide +kernel
private theorem guardRows325 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 325 5 = true := by decide +kernel
private theorem guardRows330 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 330 5 = true := by decide +kernel
private theorem guardRows335 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 335 5 = true := by decide +kernel
private theorem guardRows340 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 340 5 = true := by decide +kernel
private theorem guardRows345 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 345 5 = true := by decide +kernel
private theorem guardRows350 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 350 5 = true := by decide +kernel
private theorem guardRows355 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 355 5 = true := by decide +kernel
theorem guardGroup5 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 300 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 300 30 30 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 300 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 300 5 10 guardRows300 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 305 5 5 guardRows305 guardRows310)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 315 5 10 guardRows315 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 320 5 5 guardRows320 guardRows325))) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 330 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 330 5 10 guardRows330 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 335 5 5 guardRows335 guardRows340)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 345 5 10 guardRows345 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 350 5 5 guardRows350 guardRows355))))
end
end FrontierPricePositivity5
