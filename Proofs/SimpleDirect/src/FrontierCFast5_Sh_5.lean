/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5_Sh_5_Tile0
import FrontierCFast5_Sh_5_Tile6
import FrontierCFast5_Sh_5_Tile12
import FrontierCFast5_Sh_5_Tile18
import FrontierCFast5_Sh_5_Tile24
import FrontierCFast5_Sh_5_Tile30
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem sh4B5 : checkShBatch4 180 34 = true := by
  refine checkShBatch4_join 180 6 28 shLeaf180 ?_
  refine checkShBatch4_join 186 6 22 shLeaf186 ?_
  refine checkShBatch4_join 192 6 16 shLeaf192 ?_
  refine checkShBatch4_join 198 6 10 shLeaf198 ?_
  refine checkShBatch4_join 204 6 4 shLeaf204 ?_
  exact shLeaf210
end FrontierCFast5_ShParts
