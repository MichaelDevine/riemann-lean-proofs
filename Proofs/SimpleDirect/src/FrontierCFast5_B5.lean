/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B5_Rows0
import FrontierCFast5_B5_Rows1
namespace FrontierCFast5_B5
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem c5B5 : checkCBatch5 82 16 = true := by
  refine checkCBatch5_join 82 2 14 c5B5row0 ?_
  refine checkCBatch5_join 84 2 12 c5B5row2 ?_
  refine checkCBatch5_join 86 2 10 c5B5row4 ?_
  refine checkCBatch5_join 88 2 8 c5B5row6 ?_
  refine checkCBatch5_join 90 2 6 c5B5row8 ?_
  refine checkCBatch5_join 92 2 4 c5B5row10 ?_
  refine checkCBatch5_join 94 2 2 c5B5row12 ?_
  exact c5B5row14
end
end FrontierCFast5_B5
