/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row144sh : checkShBatch4 144 1 = true := by decide +kernel
private theorem row145sh : checkShBatch4 145 1 = true := by decide +kernel
private theorem row146sh : checkShBatch4 146 1 = true := by decide +kernel
private theorem row147sh : checkShBatch4 147 1 = true := by decide +kernel
private theorem row148sh : checkShBatch4 148 1 = true := by decide +kernel
private theorem row149sh : checkShBatch4 149 1 = true := by decide +kernel
theorem shLeaf144 : checkShBatch4 144 6 = true := by
  refine checkShBatch4_join 144 1 5 row144sh ?_
  refine checkShBatch4_join 145 1 4 row145sh ?_
  refine checkShBatch4_join 146 1 3 row146sh ?_
  refine checkShBatch4_join 147 1 2 row147sh ?_
  refine checkShBatch4_join 148 1 1 row148sh ?_
  exact row149sh
end FrontierCFast5_ShParts
