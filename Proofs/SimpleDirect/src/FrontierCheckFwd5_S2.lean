/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Supercritical class-sum vanishing shard 2 on `wStotFwd` (`DataTot` only). -/
import FrontierFwd5DataTot
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_S2
open FrontierFwd5Data FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem s2_ok : checkDeltaZero dSup2 wStotFwd supPlan2 = true := by decide +kernel
#print axioms s2_ok
end
end FrontierCheckFwd5_S2
