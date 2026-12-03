/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Extra `FHLF2` (`7`) block for multiplicity stratum `m = 5`. Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExZ5_LF_4
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_lf6_block blk_ex_FHLF2_7_Z5 5 (some 7) DistinctData5.u_Z5_FHLF2_7
end DistinctCheckExZ5_LF_4
