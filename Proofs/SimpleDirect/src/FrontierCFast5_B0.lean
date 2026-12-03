/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B0_Rows0
import FrontierCFast5_B0_Rows1
namespace FrontierCFast5_B0
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B0 : checkCBatch5 0 17 = true := by
  refine checkCBatch5_join 0 2 15 c5B0row0 ?_
  refine checkCBatch5_join 2 2 13 c5B0row2 ?_
  refine checkCBatch5_join 4 2 11 c5B0row4 ?_
  refine checkCBatch5_join 6 2 9 c5B0row6 ?_
  refine checkCBatch5_join 8 2 7 c5B0row8 ?_
  refine checkCBatch5_join 10 2 5 c5B0row10 ?_
  refine checkCBatch5_join 12 2 3 c5B0row12 ?_
  refine checkCBatch5_join 14 2 1 c5B0row14 ?_
  exact c5B0row16
end
end FrontierCFast5_B0
