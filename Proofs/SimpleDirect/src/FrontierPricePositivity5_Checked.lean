/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Strict positive-definiteness of `tabM5 / denom5` via `2^174` integer Cholesky Gram repair. -/
import FrontierPricePositivity5_Rows0
import FrontierPricePositivity5_Rows1
import FrontierPricePositivity5_Rows2
import FrontierPricePositivity5_Rows3
import FrontierPricePositivity5_Rows4
import FrontierPricePositivity5_Rows5
import FrontierPricePositivity5_Rows6
import FrontierPricePositivity5_Rows7
import FrontierPricePositivity5_Rows8
import FrontierPricePositivity5_Rows9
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
theorem guardsFastOk5 : checkGuardsFast5 tabM5 tabGram5 = true := by
  rw [fullGuardBatch]
  exact (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 0 300 280 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 0 120 180 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 0 60 60 guardGroup0 guardGroup1) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 120 60 120 guardGroup2 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 180 60 60 guardGroup3 guardGroup4))) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 300 120 160 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 300 60 60 guardGroup5 guardGroup6) (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 420 60 100 guardGroup7 (guardBatchJoin (Int.ofNat (2 ^ 174)) denom5 580 tabM5 tabGram5 480 60 40 guardGroup8 guardGroup9))))

end
end FrontierPricePositivity5
