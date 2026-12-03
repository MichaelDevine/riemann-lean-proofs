/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `abelCode` homogeneity and strict monotonicity check for `supPlan1`. -/
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_Code1
open FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem code1_ok : checkShardCodePlan dSup1 nSup1 supCodes1 supPlan1 = true := by decide +kernel
#print axioms code1_ok
end
end FrontierCheckFwd5_Code1
