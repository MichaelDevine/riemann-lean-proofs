/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ReducedProof
import ProbeFast1
namespace FrontierCFast5_B0
open FrontierCFast5 FrontierCFast5SharedTrees
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem sRow0 : checkCBatch5 0 1 = true := (reduced_eq 0 1).trans fast1
end FrontierCFast5_B0
