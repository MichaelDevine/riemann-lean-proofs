/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row156sh : checkShBatch4 156 1 = true := by decide +kernel
private theorem row157sh : checkShBatch4 157 1 = true := by decide +kernel
private theorem row158sh : checkShBatch4 158 1 = true := by decide +kernel
private theorem row159sh : checkShBatch4 159 1 = true := by decide +kernel
private theorem row160sh : checkShBatch4 160 1 = true := by decide +kernel
private theorem row161sh : checkShBatch4 161 1 = true := by decide +kernel
theorem shLeaf156 : checkShBatch4 156 6 = true := by
  refine checkShBatch4_join 156 1 5 row156sh ?_
  refine checkShBatch4_join 157 1 4 row157sh ?_
  refine checkShBatch4_join 158 1 3 row158sh ?_
  refine checkShBatch4_join 159 1 2 row159sh ?_
  refine checkShBatch4_join 160 1 1 row160sh ?_
  exact row161sh
end FrontierCFast5_ShParts
