/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Symmetry and out-of-degree `596`-class sum verification on `wRFwd` (`DataR` only). -/
import FrontierFwd5DataR
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_OutR
open FrontierFwd5Data FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem symR_ok : checkSym580 wRFwd = true := by decide +kernel
theorem outR_ok : checkDeltaMatch dOutCls wRFwd outPlan outVec = true := by decide +kernel
#print axioms symR_ok
#print axioms outR_ok
end
end FrontierCheckFwd5_OutR
