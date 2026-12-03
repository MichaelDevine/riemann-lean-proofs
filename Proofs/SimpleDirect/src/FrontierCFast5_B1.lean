/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B1_Rows0
import FrontierCFast5_B1_Rows1
namespace FrontierCFast5_B1
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B1 : checkCBatch5 17 17 = true := by
  refine checkCBatch5_join 17 2 15 c5B1row0 ?_
  refine checkCBatch5_join 19 2 13 c5B1row2 ?_
  refine checkCBatch5_join 21 2 11 c5B1row4 ?_
  refine checkCBatch5_join 23 2 9 c5B1row6 ?_
  refine checkCBatch5_join 25 2 7 c5B1row8 ?_
  refine checkCBatch5_join 27 2 5 c5B1row10 ?_
  refine checkCBatch5_join 29 2 3 c5B1row12 ?_
  refine checkCBatch5_join 31 2 1 c5B1row14 ?_
  exact c5B1row16
end
end FrontierCFast5_B1
