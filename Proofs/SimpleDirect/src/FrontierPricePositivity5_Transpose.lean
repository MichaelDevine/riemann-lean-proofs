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
theorem lRect5 : tabL5.toList.all (fun r => Nat.beq r.toList.length 580) = true := by decide +kernel
theorem lTransFast5 :
    eqMatIntH (mapToList tabLT5.toList) (fastTrans 580 (mapToList tabL5.toList)) = true := by
  decide +kernel


end
end FrontierPricePositivity5
