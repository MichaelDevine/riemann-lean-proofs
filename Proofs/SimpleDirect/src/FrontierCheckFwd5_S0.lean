/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Supercritical class-sum vanishing shard 0 on `wStotFwd` (`DataTot` only). -/
import FrontierFwd5DataTot
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_S0
open FrontierFwd5Data FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem s0_ok : checkDeltaZero dSup0 wStotFwd supPlan0 = true := by decide +kernel
#print axioms s0_ok
end
end FrontierCheckFwd5_S0
