/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row150sh : checkShBatch4 150 1 = true := by decide +kernel
private theorem row151sh : checkShBatch4 151 1 = true := by decide +kernel
private theorem row152sh : checkShBatch4 152 1 = true := by decide +kernel
private theorem row153sh : checkShBatch4 153 1 = true := by decide +kernel
private theorem row154sh : checkShBatch4 154 1 = true := by decide +kernel
private theorem row155sh : checkShBatch4 155 1 = true := by decide +kernel
theorem shLeaf150 : checkShBatch4 150 6 = true := by
  refine checkShBatch4_join 150 1 5 row150sh ?_
  refine checkShBatch4_join 151 1 4 row151sh ?_
  refine checkShBatch4_join 152 1 3 row152sh ?_
  refine checkShBatch4_join 153 1 2 row153sh ?_
  refine checkShBatch4_join 154 1 1 row154sh ?_
  exact row155sh
end FrontierCFast5_ShParts
