-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import FrontierCFast5TreeEq
namespace FrontierCFast5SharedTrees
open FrontierCFast5 Frontier580Right4 Frontier580ProductHelper FrontierCLeftMany
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem rightOK : mkRightTree4 () = rightLiteral :=
  treeEq_sound eq3 eq3_sound _ _ (by decide +kernel)
end FrontierCFast5SharedTrees
