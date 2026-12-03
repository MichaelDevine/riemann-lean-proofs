/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B6_Rows0
import FrontierCFast5_B6_Rows1
namespace FrontierCFast5_B6
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B6 : checkCBatch5 98 16 = true := by
  refine checkCBatch5_join 98 2 14 c5B6row0 ?_
  refine checkCBatch5_join 100 2 12 c5B6row2 ?_
  refine checkCBatch5_join 102 2 10 c5B6row4 ?_
  refine checkCBatch5_join 104 2 8 c5B6row6 ?_
  refine checkCBatch5_join 106 2 6 c5B6row8 ?_
  refine checkCBatch5_join 108 2 4 c5B6row10 ?_
  refine checkCBatch5_join 110 2 2 c5B6row12 ?_
  exact c5B6row14
end
end FrontierCFast5_B6
