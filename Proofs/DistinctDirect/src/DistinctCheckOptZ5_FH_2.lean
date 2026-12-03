/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Option 5 `FHLF2_2` Z-block evaluated at multiplicity stratum `m = 5`. Apache-2.0. -/
import Frontier580Data5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckOptZ5_FH_2
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_lf6_block blk_opt_FH_2_Z5 5 (some 2) Frontier580Data5.u_FHLF2_2_Z
end DistinctCheckOptZ5_FH_2
