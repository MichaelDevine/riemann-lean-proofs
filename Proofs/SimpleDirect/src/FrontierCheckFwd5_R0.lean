/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Supercritical class-sum vanishing shard 0 on `wRFwd` (`DataR` only). -/
import FrontierFwd5DataR
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_R0
open FrontierFwd5Data FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r0_ok : checkDeltaZero dSup0 wRFwd supPlan0 = true := by decide +kernel
#print axioms r0_ok
end
end FrontierCheckFwd5_R0
