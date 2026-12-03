/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `abelCode` homogeneity and strict monotonicity check for `supPlan0`. -/
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_Code0
open FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem code0_ok : checkShardCodePlan dSup0 nSup0 supCodes0 supPlan0 = true := by decide +kernel
#print axioms code0_ok
theorem supChain_ok : checkSupChain supCodes0 supCodes1 supCodes2 supCodes3 = true := by decide +kernel
#print axioms supChain_ok
end
end FrontierCheckFwd5_Code0
