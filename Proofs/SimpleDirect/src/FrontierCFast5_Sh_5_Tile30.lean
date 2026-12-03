/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row210sh : checkShBatch4 210 1 = true := by decide +kernel
private theorem row211sh : checkShBatch4 211 1 = true := by decide +kernel
private theorem row212sh : checkShBatch4 212 1 = true := by decide +kernel
private theorem row213sh : checkShBatch4 213 1 = true := by decide +kernel
theorem shLeaf210 : checkShBatch4 210 4 = true := by
  refine checkShBatch4_join 210 1 3 row210sh ?_
  refine checkShBatch4_join 211 1 2 row211sh ?_
  refine checkShBatch4_join 212 1 1 row212sh ?_
  exact row213sh
end FrontierCFast5_ShParts
