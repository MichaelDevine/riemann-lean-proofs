/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Supercritical class-sum vanishing shard 3 on `wStotFwd` (`DataTot` only). -/
import FrontierFwd5DataTot
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_S3
open FrontierFwd5Data FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem s3_ok : checkDeltaZero dSup3 wStotFwd supPlan3 = true := by decide +kernel
#print axioms s3_ok
end
end FrontierCheckFwd5_S3
