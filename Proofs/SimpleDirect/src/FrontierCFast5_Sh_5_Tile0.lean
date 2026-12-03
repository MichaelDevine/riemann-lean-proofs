/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row180sh : checkShBatch4 180 1 = true := by decide +kernel
private theorem row181sh : checkShBatch4 181 1 = true := by decide +kernel
private theorem row182sh : checkShBatch4 182 1 = true := by decide +kernel
private theorem row183sh : checkShBatch4 183 1 = true := by decide +kernel
private theorem row184sh : checkShBatch4 184 1 = true := by decide +kernel
private theorem row185sh : checkShBatch4 185 1 = true := by decide +kernel
theorem shLeaf180 : checkShBatch4 180 6 = true := by
  refine checkShBatch4_join 180 1 5 row180sh ?_
  refine checkShBatch4_join 181 1 4 row181sh ?_
  refine checkShBatch4_join 182 1 3 row182sh ?_
  refine checkShBatch4_join 183 1 2 row183sh ?_
  refine checkShBatch4_join 184 1 1 row184sh ?_
  exact row185sh
end FrontierCFast5_ShParts
