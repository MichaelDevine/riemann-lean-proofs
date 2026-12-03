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
private theorem guardRows120 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 120 5 = true := by decide +kernel
private theorem guardRows125 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 125 5 = true := by decide +kernel
private theorem guardRows130 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 130 5 = true := by decide +kernel
private theorem guardRows135 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 135 5 = true := by decide +kernel
private theorem guardRows140 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 140 5 = true := by decide +kernel
private theorem guardRows145 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 145 5 = true := by decide +kernel
private theorem guardRows150 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 150 5 = true := by decide +kernel
private theorem guardRows155 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 155 5 = true := by decide +kernel
private theorem guardRows160 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 160 5 = true := by decide +kernel
private theorem guardRows165 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 165 5 = true := by decide +kernel
private theorem guardRows170 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 170 5 = true := by decide +kernel
private theorem guardRows175 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 175 5 = true := by decide +kernel
theorem guardGroup2 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 120 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 120 30 30 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 120 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 120 5 10 guardRows120 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 125 5 5 guardRows125 guardRows130)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 135 5 10 guardRows135 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 140 5 5 guardRows140 guardRows145))) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 150 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 150 5 10 guardRows150 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 155 5 5 guardRows155 guardRows160)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 165 5 10 guardRows165 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 170 5 5 guardRows170 guardRows175))))
end
end FrontierPricePositivity5
