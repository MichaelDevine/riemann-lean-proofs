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
private theorem guardRows540 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 540 5 = true := by decide +kernel
private theorem guardRows545 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 545 5 = true := by decide +kernel
private theorem guardRows550 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 550 5 = true := by decide +kernel
private theorem guardRows555 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 555 5 = true := by decide +kernel
private theorem guardRows560 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 560 5 = true := by decide +kernel
private theorem guardRows565 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 565 5 = true := by decide +kernel
private theorem guardRows570 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 570 5 = true := by decide +kernel
private theorem guardRows575 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 575 5 = true := by decide +kernel
theorem guardGroup9 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 540 40 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 540 20 20 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 540 10 10 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 540 5 5 guardRows540 guardRows545) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 550 5 5 guardRows550 guardRows555)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 560 10 10 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 560 5 5 guardRows560 guardRows565) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 570 5 5 guardRows570 guardRows575)))
end
end FrontierPricePositivity5
