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
private theorem guardRows420 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 420 5 = true := by decide +kernel
private theorem guardRows425 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 425 5 = true := by decide +kernel
private theorem guardRows430 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 430 5 = true := by decide +kernel
private theorem guardRows435 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 435 5 = true := by decide +kernel
private theorem guardRows440 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 440 5 = true := by decide +kernel
private theorem guardRows445 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 445 5 = true := by decide +kernel
private theorem guardRows450 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 450 5 = true := by decide +kernel
private theorem guardRows455 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 455 5 = true := by decide +kernel
private theorem guardRows460 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 460 5 = true := by decide +kernel
private theorem guardRows465 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 465 5 = true := by decide +kernel
private theorem guardRows470 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 470 5 = true := by decide +kernel
private theorem guardRows475 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 475 5 = true := by decide +kernel
theorem guardGroup7 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 420 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 420 30 30 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 420 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 420 5 10 guardRows420 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 425 5 5 guardRows425 guardRows430)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 435 5 10 guardRows435 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 440 5 5 guardRows440 guardRows445))) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 450 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 450 5 10 guardRows450 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 455 5 5 guardRows455 guardRows460)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 465 5 10 guardRows465 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 470 5 5 guardRows470 guardRows475))))
end
end FrontierPricePositivity5
