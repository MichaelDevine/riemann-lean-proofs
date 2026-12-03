/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Data
namespace FrontierCFast5_B8
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B8row8 : checkCBatch5 138 2 = true := by decide +kernel
theorem c5B8row10 : checkCBatch5 140 2 = true := by decide +kernel
theorem c5B8row12 : checkCBatch5 142 2 = true := by decide +kernel
theorem c5B8row14 : checkCBatch5 144 2 = true := by decide +kernel
end
end FrontierCFast5_B8
