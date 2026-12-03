/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B7_Rows0
import FrontierCFast5_B7_Rows1
namespace FrontierCFast5_B7
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B7 : checkCBatch5 114 16 = true := by
  refine checkCBatch5_join 114 2 14 c5B7row0 ?_
  refine checkCBatch5_join 116 2 12 c5B7row2 ?_
  refine checkCBatch5_join 118 2 10 c5B7row4 ?_
  refine checkCBatch5_join 120 2 8 c5B7row6 ?_
  refine checkCBatch5_join 122 2 6 c5B7row8 ?_
  refine checkCBatch5_join 124 2 4 c5B7row10 ?_
  refine checkCBatch5_join 126 2 2 c5B7row12 ?_
  exact c5B7row14
end
end FrontierCFast5_B7
