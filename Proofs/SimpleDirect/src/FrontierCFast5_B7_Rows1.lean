/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Data
namespace FrontierCFast5_B7
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B7row8 : checkCBatch5 122 2 = true := by decide +kernel
theorem c5B7row10 : checkCBatch5 124 2 = true := by decide +kernel
theorem c5B7row12 : checkCBatch5 126 2 = true := by decide +kernel
theorem c5B7row14 : checkCBatch5 128 2 = true := by decide +kernel
end
end FrontierCFast5_B7
