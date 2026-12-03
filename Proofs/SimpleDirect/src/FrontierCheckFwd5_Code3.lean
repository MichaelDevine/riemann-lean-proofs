/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `abelCode` homogeneity and strict monotonicity check for `supPlan3`. -/
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_Code3
open FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem code3_ok : checkShardCodePlan dSup3 nSup3 supCodes3 supPlan3 = true := by decide +kernel
#print axioms code3_ok
end
end FrontierCheckFwd5_Code3
