/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ReducedProof
namespace FrontierCFast5_B4
open FrontierCFast5 FrontierCFast5SharedTrees
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem sRow71 : checkCBatch5 71 1 = true := (reduced_eq 71 1).trans (by decide +kernel)
end FrontierCFast5_B4
