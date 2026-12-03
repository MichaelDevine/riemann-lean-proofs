/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Supercritical class-sum vanishing shard 3 on `wRFwd` (`DataR` only). -/
import FrontierFwd5DataR
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_R3
open FrontierFwd5Data FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r3_ok : checkDeltaZero dSup3 wRFwd supPlan3 = true := by decide +kernel
#print axioms r3_ok
end
end FrontierCheckFwd5_R3
