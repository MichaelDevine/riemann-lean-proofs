/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree `PPT12` block witness (`B = 4, m = 2`). Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExZ2_4
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_ppt12_block blk_Z2_PPT12_4 2 4 DistinctData5.u_Z2_PPT12_4

#print axioms blk_Z2_PPT12_4
end DistinctCheckExZ2_4
