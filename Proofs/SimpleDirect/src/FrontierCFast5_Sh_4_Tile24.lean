/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row168sh : checkShBatch4 168 1 = true := by decide +kernel
private theorem row169sh : checkShBatch4 169 1 = true := by decide +kernel
private theorem row170sh : checkShBatch4 170 1 = true := by decide +kernel
private theorem row171sh : checkShBatch4 171 1 = true := by decide +kernel
private theorem row172sh : checkShBatch4 172 1 = true := by decide +kernel
private theorem row173sh : checkShBatch4 173 1 = true := by decide +kernel
theorem shLeaf168 : checkShBatch4 168 6 = true := by
  refine checkShBatch4_join 168 1 5 row168sh ?_
  refine checkShBatch4_join 169 1 4 row169sh ?_
  refine checkShBatch4_join 170 1 3 row170sh ?_
  refine checkShBatch4_join 171 1 2 row171sh ?_
  refine checkShBatch4_join 172 1 1 row172sh ?_
  exact row173sh
end FrontierCFast5_ShParts
