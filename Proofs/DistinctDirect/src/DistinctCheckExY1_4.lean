/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree `PPT12` block witness (`B = 4, m = 1`). Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExY1_4
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_ppt12_block blk_Y1_PPT12_4 1 4 DistinctData5.u_Y1_PPT12_4

#print axioms blk_Y1_PPT12_4
end DistinctCheckExY1_4
