/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree `PPT12` block witness (`B = 2, m = 2`). Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExZ2_3
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_ppt12_block blk_Z2_PPT12_2 2 2 DistinctData5.u_Z2_PPT12_2

#print axioms blk_Z2_PPT12_2
end DistinctCheckExZ2_3
