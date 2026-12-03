/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Data
namespace FrontierCFast5_B6
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B6row0 : checkCBatch5 98 2 = true := by decide +kernel
theorem c5B6row2 : checkCBatch5 100 2 = true := by decide +kernel
theorem c5B6row4 : checkCBatch5 102 2 = true := by decide +kernel
theorem c5B6row6 : checkCBatch5 104 2 = true := by decide +kernel
end
end FrontierCFast5_B6
