/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row192sh : checkShBatch4 192 1 = true := by decide +kernel
private theorem row193sh : checkShBatch4 193 1 = true := by decide +kernel
private theorem row194sh : checkShBatch4 194 1 = true := by decide +kernel
private theorem row195sh : checkShBatch4 195 1 = true := by decide +kernel
private theorem row196sh : checkShBatch4 196 1 = true := by decide +kernel
private theorem row197sh : checkShBatch4 197 1 = true := by decide +kernel
theorem shLeaf192 : checkShBatch4 192 6 = true := by
  refine checkShBatch4_join 192 1 5 row192sh ?_
  refine checkShBatch4_join 193 1 4 row193sh ?_
  refine checkShBatch4_join 194 1 3 row194sh ?_
  refine checkShBatch4_join 195 1 2 row195sh ?_
  refine checkShBatch4_join 196 1 1 row196sh ?_
  exact row197sh
end FrontierCFast5_ShParts
