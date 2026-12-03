/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Extra `FHLF2` (`8`) block for multiplicity stratum `m = 5`. Apache-2.0. -/
import DistinctData5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckExZ5_LF_5
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_lf6_block blk_ex_FHLF2_8_Z5 5 (some 8) DistinctData5.u_Z5_FHLF2_8
end DistinctCheckExZ5_LF_5
