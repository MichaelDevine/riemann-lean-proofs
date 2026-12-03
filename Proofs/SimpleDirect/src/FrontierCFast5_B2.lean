/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B2_Rows0
import FrontierCFast5_B2_Rows1
namespace FrontierCFast5_B2
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B2 : checkCBatch5 34 16 = true := by
  refine checkCBatch5_join 34 2 14 c5B2row0 ?_
  refine checkCBatch5_join 36 2 12 c5B2row2 ?_
  refine checkCBatch5_join 38 2 10 c5B2row4 ?_
  refine checkCBatch5_join 40 2 8 c5B2row6 ?_
  refine checkCBatch5_join 42 2 6 c5B2row8 ?_
  refine checkCBatch5_join 44 2 4 c5B2row10 ?_
  refine checkCBatch5_join 46 2 2 c5B2row12 ?_
  exact c5B2row14
end
end FrontierCFast5_B2
