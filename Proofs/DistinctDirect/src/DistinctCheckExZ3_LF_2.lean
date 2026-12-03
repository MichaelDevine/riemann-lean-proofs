/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Extra `FHLF2` (`4`) block for multiplicity stratum `m = 3`. Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExZ3_LF_2
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_lf6_block blk_ex_FHLF2_4_Z3 3 (some 4) DistinctData5.u_Z3_FHLF2_4
end DistinctCheckExZ3_LF_2
