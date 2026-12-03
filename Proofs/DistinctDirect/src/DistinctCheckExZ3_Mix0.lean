/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Extra `PPT` (`B = 4`) block for multiplicity stratum `m = 3`. Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExZ3_Mix0
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_ppt6_block blk_ex_PPT_4_Z3 3 4 DistinctData5.u_Z3_PPT_4
end DistinctCheckExZ3_Mix0
