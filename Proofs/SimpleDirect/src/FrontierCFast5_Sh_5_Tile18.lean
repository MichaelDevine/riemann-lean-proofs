/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row198sh : checkShBatch4 198 1 = true := by decide +kernel
private theorem row199sh : checkShBatch4 199 1 = true := by decide +kernel
private theorem row200sh : checkShBatch4 200 1 = true := by decide +kernel
private theorem row201sh : checkShBatch4 201 1 = true := by decide +kernel
private theorem row202sh : checkShBatch4 202 1 = true := by decide +kernel
private theorem row203sh : checkShBatch4 203 1 = true := by decide +kernel
theorem shLeaf198 : checkShBatch4 198 6 = true := by
  refine checkShBatch4_join 198 1 5 row198sh ?_
  refine checkShBatch4_join 199 1 4 row199sh ?_
  refine checkShBatch4_join 200 1 3 row200sh ?_
  refine checkShBatch4_join 201 1 2 row201sh ?_
  refine checkShBatch4_join 202 1 1 row202sh ?_
  exact row203sh
end FrontierCFast5_ShParts
