/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Extra `PPT` (`B = 6`) block for multiplicity stratum `m = 4`. Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExZ4_Mix1
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_ppt6_block blk_ex_PPT_6_Z4 4 6 DistinctData5.u_Z4_PPT_6
end DistinctCheckExZ4_Mix1
