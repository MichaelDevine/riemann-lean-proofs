/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Option 5 `LF3` Z-block evaluated at multiplicity stratum `m = 5`. Apache-2.0. -/
import Frontier580Data5
import DistinctBlock6Elab
set_option Elab.async false
namespace DistinctCheckOptZ5_LF3
open DistinctBlock6Elab
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_lf6_block blk_opt_LF3_Z5 5 none Frontier580Data5.u_LF3_Z

#print axioms blk_opt_LF3_Z5
end DistinctCheckOptZ5_LF3
