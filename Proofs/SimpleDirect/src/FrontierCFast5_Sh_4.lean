/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5_Sh_4_Tile0
import FrontierCFast5_Sh_4_Tile6
import FrontierCFast5_Sh_4_Tile12
import FrontierCFast5_Sh_4_Tile18
import FrontierCFast5_Sh_4_Tile24
import FrontierCFast5_Sh_4_Tile30
namespace FrontierCFast5_ShParts
open FrontierCFast5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem sh4B4 : checkShBatch4 144 36 = true := by
  refine checkShBatch4_join 144 6 30 shLeaf144 ?_
  refine checkShBatch4_join 150 6 24 shLeaf150 ?_
  refine checkShBatch4_join 156 6 18 shLeaf156 ?_
  refine checkShBatch4_join 162 6 12 shLeaf162 ?_
  refine checkShBatch4_join 168 6 6 shLeaf168 ?_
  exact shLeaf174
end FrontierCFast5_ShParts
