/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row162sh : checkShBatch4 162 1 = true := by decide +kernel
private theorem row163sh : checkShBatch4 163 1 = true := by decide +kernel
private theorem row164sh : checkShBatch4 164 1 = true := by decide +kernel
private theorem row165sh : checkShBatch4 165 1 = true := by decide +kernel
private theorem row166sh : checkShBatch4 166 1 = true := by decide +kernel
private theorem row167sh : checkShBatch4 167 1 = true := by decide +kernel
theorem shLeaf162 : checkShBatch4 162 6 = true := by
  refine checkShBatch4_join 162 1 5 row162sh ?_
  refine checkShBatch4_join 163 1 4 row163sh ?_
  refine checkShBatch4_join 164 1 3 row164sh ?_
  refine checkShBatch4_join 165 1 2 row165sh ?_
  refine checkShBatch4_join 166 1 1 row166sh ?_
  exact row167sh
end FrontierCFast5_ShParts
