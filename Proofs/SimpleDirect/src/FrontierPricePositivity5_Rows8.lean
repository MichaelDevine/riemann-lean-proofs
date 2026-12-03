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
private theorem guardRows480 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 480 5 = true := by decide +kernel
private theorem guardRows485 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 485 5 = true := by decide +kernel
private theorem guardRows490 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 490 5 = true := by decide +kernel
private theorem guardRows495 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 495 5 = true := by decide +kernel
private theorem guardRows500 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 500 5 = true := by decide +kernel
private theorem guardRows505 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 505 5 = true := by decide +kernel
private theorem guardRows510 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 510 5 = true := by decide +kernel
private theorem guardRows515 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 515 5 = true := by decide +kernel
private theorem guardRows520 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 520 5 = true := by decide +kernel
private theorem guardRows525 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 525 5 = true := by decide +kernel
private theorem guardRows530 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 530 5 = true := by decide +kernel
private theorem guardRows535 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 535 5 = true := by decide +kernel
theorem guardGroup8 : guardBatch (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 480 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 480 30 30 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 480 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 480 5 10 guardRows480 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 485 5 5 guardRows485 guardRows490)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 495 5 10 guardRows495 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 500 5 5 guardRows500 guardRows505))) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 510 15 15 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 510 5 10 guardRows510 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 515 5 5 guardRows515 guardRows520)) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 525 5 10 guardRows525 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 530 5 5 guardRows530 guardRows535))))
end
end FrontierPricePositivity5
