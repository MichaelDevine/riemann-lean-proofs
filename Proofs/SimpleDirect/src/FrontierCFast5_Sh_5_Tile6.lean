/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row186sh : checkShBatch4 186 1 = true := by decide +kernel
private theorem row187sh : checkShBatch4 187 1 = true := by decide +kernel
private theorem row188sh : checkShBatch4 188 1 = true := by decide +kernel
private theorem row189sh : checkShBatch4 189 1 = true := by decide +kernel
private theorem row190sh : checkShBatch4 190 1 = true := by decide +kernel
private theorem row191sh : checkShBatch4 191 1 = true := by decide +kernel
theorem shLeaf186 : checkShBatch4 186 6 = true := by
  refine checkShBatch4_join 186 1 5 row186sh ?_
  refine checkShBatch4_join 187 1 4 row187sh ?_
  refine checkShBatch4_join 188 1 3 row188sh ?_
  refine checkShBatch4_join 189 1 2 row189sh ?_
  refine checkShBatch4_join 190 1 1 row190sh ?_
  exact row191sh
end FrontierCFast5_ShParts
