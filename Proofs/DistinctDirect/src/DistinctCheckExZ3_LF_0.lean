/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Extra `LF3` (`None`) block for multiplicity stratum `m = 3`. Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExZ3_LF_0
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_lf6_block blk_ex_LF3_all_Z3 3 none DistinctData5.u_Z3_LF3_all
end DistinctCheckExZ3_LF_0
