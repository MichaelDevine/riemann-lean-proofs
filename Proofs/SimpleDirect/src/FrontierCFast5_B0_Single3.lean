/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ReducedProof
namespace FrontierCFast5_B0
open FrontierCFast5 FrontierCFast5SharedTrees
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem sRow3 : checkCBatch5 3 1 = true := (reduced_eq 3 1).trans (by decide +kernel)
end FrontierCFast5_B0
