/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ReducedProof
namespace FrontierCFast5_B4
open FrontierCFast5 FrontierCFast5SharedTrees
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem sRow78 : checkCBatch5 78 1 = true := (reduced_eq 78 1).trans (by decide +kernel)
end FrontierCFast5_B4
