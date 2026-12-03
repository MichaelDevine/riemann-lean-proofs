/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row174sh : checkShBatch4 174 1 = true := by decide +kernel
private theorem row175sh : checkShBatch4 175 1 = true := by decide +kernel
private theorem row176sh : checkShBatch4 176 1 = true := by decide +kernel
private theorem row177sh : checkShBatch4 177 1 = true := by decide +kernel
private theorem row178sh : checkShBatch4 178 1 = true := by decide +kernel
private theorem row179sh : checkShBatch4 179 1 = true := by decide +kernel
theorem shLeaf174 : checkShBatch4 174 6 = true := by
  refine checkShBatch4_join 174 1 5 row174sh ?_
  refine checkShBatch4_join 175 1 4 row175sh ?_
  refine checkShBatch4_join 176 1 3 row176sh ?_
  refine checkShBatch4_join 177 1 2 row177sh ?_
  refine checkShBatch4_join 178 1 1 row178sh ?_
  exact row179sh
end FrontierCFast5_ShParts
