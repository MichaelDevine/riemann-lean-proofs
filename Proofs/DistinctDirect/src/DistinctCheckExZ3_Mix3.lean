/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Extra `PPT21` (`B = 5`) block for multiplicity stratum `m = 3`. Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExZ3_Mix3
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_ppt21_block blk_ex_PPT21_5_Z3 3 5 DistinctData5.u_Z3_PPT21_5
end DistinctCheckExZ3_Mix3
