/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B4_Rows0
import FrontierCFast5_B4_Rows1
namespace FrontierCFast5_B4
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B4 : checkCBatch5 66 16 = true := by
  refine checkCBatch5_join 66 2 14 c5B4row0 ?_
  refine checkCBatch5_join 68 2 12 c5B4row2 ?_
  refine checkCBatch5_join 70 2 10 c5B4row4 ?_
  refine checkCBatch5_join 72 2 8 c5B4row6 ?_
  refine checkCBatch5_join 74 2 6 c5B4row8 ?_
  refine checkCBatch5_join 76 2 4 c5B4row10 ?_
  refine checkCBatch5_join 78 2 2 c5B4row12 ?_
  exact c5B4row14
end
end FrontierCFast5_B4
