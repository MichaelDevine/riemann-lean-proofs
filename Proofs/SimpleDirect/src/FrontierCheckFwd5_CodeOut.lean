/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `abelCode` homogeneity and strict monotonicity check for `outPlan` and `outVec`. -/
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_CodeOut
open FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem codeOut_ok : checkShardCodePlan dOutCls nOutCls outCodes outPlan = true := by decide +kernel
theorem outVec_len : outVec.toList.length = nOutCls := by decide +kernel
#print axioms codeOut_ok
#print axioms outVec_len
end
end FrontierCheckFwd5_CodeOut
