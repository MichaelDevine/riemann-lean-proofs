/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Supercritical class-sum vanishing shard 2 on `wRFwd` (`DataR` only). -/
import FrontierFwd5DataR
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_R2
open FrontierFwd5Data FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r2_ok : checkDeltaZero dSup2 wRFwd supPlan2 = true := by decide +kernel
#print axioms r2_ok
end
end FrontierCheckFwd5_R2
