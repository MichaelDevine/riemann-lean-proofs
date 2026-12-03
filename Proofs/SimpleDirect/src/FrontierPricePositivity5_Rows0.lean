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
private theorem guardRows0 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 0 5 = true := by decide +kernel
private theorem guardRows5 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 5 5 = true := by decide +kernel
private theorem guardRows10 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 10 5 = true := by decide +kernel
private theorem guardRows15 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 15 5 = true := by decide +kernel
private theorem guardRows20 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 20 5 = true := by decide +kernel
private theorem guardRows25 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 25 5 = true := by decide +kernel
private theorem guardRows30 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 30 5 = true := by decide +kernel
private theorem guardRows35 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 35 5 = true := by decide +kernel
private theorem guardRows40 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 40 5 = true := by decide +kernel
private theorem guardRows45 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 45 5 = true := by decide +kernel
private theorem guardRows50 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 50 5 = true := by decide +kernel
private theorem guardRows55 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 55 5 = true := by decide +kernel
theorem guardGroup0 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 0 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 0 30 30 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 0 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 0 5 10 guardRows0 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 5 5 5 guardRows5 guardRows10)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 15 5 10 guardRows15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 20 5 5 guardRows20 guardRows25))) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 30 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 30 5 10 guardRows30 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 35 5 5 guardRows35 guardRows40)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 45 5 10 guardRows45 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 50 5 5 guardRows50 guardRows55))))
end
end FrontierPricePositivity5
