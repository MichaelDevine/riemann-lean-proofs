/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `abelCode` homogeneity and strict monotonicity check for `supPlan2`. -/
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_Code2
open FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem code2_ok : checkShardCodePlan dSup2 nSup2 supCodes2 supPlan2 = true := by decide +kernel
#print axioms code2_ok
end
end FrontierCheckFwd5_Code2
