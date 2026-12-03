/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row204sh : checkShBatch4 204 1 = true := by decide +kernel
private theorem row205sh : checkShBatch4 205 1 = true := by decide +kernel
private theorem row206sh : checkShBatch4 206 1 = true := by decide +kernel
private theorem row207sh : checkShBatch4 207 1 = true := by decide +kernel
private theorem row208sh : checkShBatch4 208 1 = true := by decide +kernel
private theorem row209sh : checkShBatch4 209 1 = true := by decide +kernel
theorem shLeaf204 : checkShBatch4 204 6 = true := by
  refine checkShBatch4_join 204 1 5 row204sh ?_
  refine checkShBatch4_join 205 1 4 row205sh ?_
  refine checkShBatch4_join 206 1 3 row206sh ?_
  refine checkShBatch4_join 207 1 2 row207sh ?_
  refine checkShBatch4_join 208 1 1 row208sh ?_
  exact row209sh
end FrontierCFast5_ShParts
