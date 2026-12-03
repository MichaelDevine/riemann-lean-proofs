/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree `PPT21` block witness (`B = 3, m = 1`). Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExY1_0
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_ppt21_block blk_Y1_PPT21_3 1 3 DistinctData5.u_Y1_PPT21_3

#print axioms blk_Y1_PPT21_3
end DistinctCheckExY1_0
