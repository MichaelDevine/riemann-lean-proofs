/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Supercritical class-sum vanishing shard 1 on `wRFwd` (`DataR` only). -/
import FrontierFwd5DataR
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_R1
open FrontierFwd5Data FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r1_ok : checkDeltaZero dSup1 wRFwd supPlan1 = true := by decide +kernel
#print axioms r1_ok
end
end FrontierCheckFwd5_R1
