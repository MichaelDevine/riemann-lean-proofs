/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree `PPT21` block witness (`B = 5, m = 2`). Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExZ2_1
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_ppt21_block blk_Z2_PPT21_5 2 5 DistinctData5.u_Z2_PPT21_5

#print axioms blk_Z2_PPT21_5
end DistinctCheckExZ2_1
