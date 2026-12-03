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
private theorem guardRows180 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 180 5 = true := by decide +kernel
private theorem guardRows185 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 185 5 = true := by decide +kernel
private theorem guardRows190 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 190 5 = true := by decide +kernel
private theorem guardRows195 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 195 5 = true := by decide +kernel
private theorem guardRows200 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 200 5 = true := by decide +kernel
private theorem guardRows205 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 205 5 = true := by decide +kernel
private theorem guardRows210 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 210 5 = true := by decide +kernel
private theorem guardRows215 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 215 5 = true := by decide +kernel
private theorem guardRows220 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 220 5 = true := by decide +kernel
private theorem guardRows225 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 225 5 = true := by decide +kernel
private theorem guardRows230 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 230 5 = true := by decide +kernel
private theorem guardRows235 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 235 5 = true := by decide +kernel
theorem guardGroup3 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 180 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 180 30 30 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 180 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 180 5 10 guardRows180 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 185 5 5 guardRows185 guardRows190)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 195 5 10 guardRows195 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 200 5 5 guardRows200 guardRows205))) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 210 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 210 5 10 guardRows210 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 215 5 5 guardRows215 guardRows220)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 225 5 10 guardRows225 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 230 5 5 guardRows230 guardRows235))))
end
end FrontierPricePositivity5
