/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Symmetry and out-of-degree `596`-class sum verification on `wStotFwd` (`DataTot` only). -/
import FrontierFwd5DataTot
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_OutS
open FrontierFwd5Data FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem symS_ok : checkSym580 wStotFwd = true := by decide +kernel
theorem outS_ok : checkDeltaMatch dOutCls wStotFwd outPlan outVec = true := by decide +kernel
#print axioms symS_ok
#print axioms outS_ok
end
end FrontierCheckFwd5_OutS
