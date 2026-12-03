/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Data
namespace FrontierCFast5_B8
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B8row0 : checkCBatch5 130 2 = true := by decide +kernel
theorem c5B8row2 : checkCBatch5 132 2 = true := by decide +kernel
theorem c5B8row4 : checkCBatch5 134 2 = true := by decide +kernel
theorem c5B8row6 : checkCBatch5 136 2 = true := by decide +kernel
end
end FrontierCFast5_B8
