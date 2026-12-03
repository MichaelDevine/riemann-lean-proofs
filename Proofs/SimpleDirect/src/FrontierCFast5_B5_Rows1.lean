/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Data
namespace FrontierCFast5_B5
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B5row8 : checkCBatch5 90 2 = true := by decide +kernel
theorem c5B5row10 : checkCBatch5 92 2 = true := by decide +kernel
theorem c5B5row12 : checkCBatch5 94 2 = true := by decide +kernel
theorem c5B5row14 : checkCBatch5 96 2 = true := by decide +kernel
end
end FrontierCFast5_B5
