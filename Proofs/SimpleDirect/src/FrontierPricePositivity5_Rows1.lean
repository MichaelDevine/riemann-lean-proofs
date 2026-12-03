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
private theorem guardRows60 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 60 5 = true := by decide +kernel
private theorem guardRows65 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 65 5 = true := by decide +kernel
private theorem guardRows70 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 70 5 = true := by decide +kernel
private theorem guardRows75 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 75 5 = true := by decide +kernel
private theorem guardRows80 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 80 5 = true := by decide +kernel
private theorem guardRows85 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 85 5 = true := by decide +kernel
private theorem guardRows90 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 90 5 = true := by decide +kernel
private theorem guardRows95 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 95 5 = true := by decide +kernel
private theorem guardRows100 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 100 5 = true := by decide +kernel
private theorem guardRows105 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 105 5 = true := by decide +kernel
private theorem guardRows110 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 110 5 = true := by decide +kernel
private theorem guardRows115 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 115 5 = true := by decide +kernel
theorem guardGroup1 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 60 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 60 30 30 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 60 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 60 5 10 guardRows60 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 65 5 5 guardRows65 guardRows70)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 75 5 10 guardRows75 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 80 5 5 guardRows80 guardRows85))) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 90 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 90 5 10 guardRows90 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 95 5 5 guardRows95 guardRows100)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 105 5 10 guardRows105 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 110 5 5 guardRows110 guardRows115))))
end
end FrontierPricePositivity5
