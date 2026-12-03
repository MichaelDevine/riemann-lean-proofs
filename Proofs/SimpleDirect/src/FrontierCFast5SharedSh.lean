-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import FrontierCFast5TreeEq
namespace FrontierCFast5SharedTrees
open FrontierCFast5 Frontier580Right4 Frontier580ProductHelper FrontierCLeftMany
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem shOK : mkShTreeOf shTabLit4 = shLiteral :=
  treeEq_sound _ (treeEq_sound eqIntH (fun _ _ => eqIntH_eq)) _ _ (by decide +kernel)
end FrontierCFast5SharedTrees
