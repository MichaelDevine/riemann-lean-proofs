/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ReducedProof
namespace FrontierCFast5_B6
open FrontierCFast5 FrontierCFast5SharedTrees
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem sRow106 : checkCBatch5 106 1 = true := (reduced_eq 106 1).trans (by decide +kernel)
end FrontierCFast5_B6
