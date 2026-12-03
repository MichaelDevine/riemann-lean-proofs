-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import FrontierCFast5Reduced
namespace FrontierCFast5SharedTrees
open FrontierCFast5 Frontier580Right4 Frontier580ProductHelper FrontierCLeftMany
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem fast1 : reduced 0 1 = true := by decide +kernel
end FrontierCFast5SharedTrees
