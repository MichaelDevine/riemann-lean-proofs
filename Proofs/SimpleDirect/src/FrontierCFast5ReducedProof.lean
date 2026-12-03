-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import FrontierCFast5Reduced
import FrontierCFast5SharedSh
import FrontierCFast5SharedRight
namespace FrontierCFast5SharedTrees
open FrontierCFast5 Frontier580Right4 Frontier580ProductHelper FrontierCLeftMany
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem reduced_eq (start len : ℕ) : checkCBatch5 start len = reduced start len := by
  change checkCBatchWith4 shTabLit4 splitTableLit4 cLit146 start len = _
  rw [checkCBatchWith4_eq, shOK, rightOK]
  unfold reduced
  rw [btreeGetFast_fun_eq]
end FrontierCFast5SharedTrees
