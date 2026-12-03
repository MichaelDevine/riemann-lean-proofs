/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B3_Rows0
import FrontierCFast5_B3_Rows1
namespace FrontierCFast5_B3
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B3 : checkCBatch5 50 16 = true := by
  refine checkCBatch5_join 50 2 14 c5B3row0 ?_
  refine checkCBatch5_join 52 2 12 c5B3row2 ?_
  refine checkCBatch5_join 54 2 10 c5B3row4 ?_
  refine checkCBatch5_join 56 2 8 c5B3row6 ?_
  refine checkCBatch5_join 58 2 6 c5B3row8 ?_
  refine checkCBatch5_join 60 2 4 c5B3row10 ?_
  refine checkCBatch5_join 62 2 2 c5B3row12 ?_
  exact c5B3row14
end
end FrontierCFast5_B3
