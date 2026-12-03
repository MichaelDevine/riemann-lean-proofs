-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import FrontierCFast5SharedTrees
namespace FrontierCFast5SharedTrees
open FrontierCFast5 Frontier580Right4 Frontier580ProductHelper FrontierCLeftMany
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def reduced (start len : ℕ) : Bool :=
  checkCRowSlice4 (fun rw si => buildRowLT4 rw si (btreeGetFast shLiteral))
    rightLiteral (splitTableLit4.toList.map Array.toList) (cLit146.toList.drop start)
    (FrontierCLeftAssemble.wLit.toList.drop start) (slotIdxManyLit.toList.drop start) len
end FrontierCFast5SharedTrees
