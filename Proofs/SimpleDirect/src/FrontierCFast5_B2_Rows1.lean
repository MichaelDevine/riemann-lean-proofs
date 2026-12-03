/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Data
namespace FrontierCFast5_B2
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B2row8 : checkCBatch5 42 2 = true := by decide +kernel
theorem c5B2row10 : checkCBatch5 44 2 = true := by decide +kernel
theorem c5B2row12 : checkCBatch5 46 2 = true := by decide +kernel
theorem c5B2row14 : checkCBatch5 48 2 = true := by decide +kernel
end
end FrontierCFast5_B2
