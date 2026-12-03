/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B8_Rows0
import FrontierCFast5_B8_Rows1
namespace FrontierCFast5_B8
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B8 : checkCBatch5 130 16 = true := by
  refine checkCBatch5_join 130 2 14 c5B8row0 ?_
  refine checkCBatch5_join 132 2 12 c5B8row2 ?_
  refine checkCBatch5_join 134 2 10 c5B8row4 ?_
  refine checkCBatch5_join 136 2 8 c5B8row6 ?_
  refine checkCBatch5_join 138 2 6 c5B8row8 ?_
  refine checkCBatch5_join 140 2 4 c5B8row10 ?_
  refine checkCBatch5_join 142 2 2 c5B8row12 ?_
  exact c5B8row14
end
end FrontierCFast5_B8
