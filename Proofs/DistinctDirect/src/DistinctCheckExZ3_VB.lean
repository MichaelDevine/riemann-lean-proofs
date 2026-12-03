/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Extra `VB4` blocks for multiplicity stratum `m = 3`. Apache-2.0. -/
import DistinctData5
import FrontierPriceVB4
set_option Elab.async false
namespace DistinctCheckExZ3_VB
open FrontierPriceVB4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_cut4_block blk_ex_VB4_3_Z3 3 DistinctData5.u_Z3_VB4_3
frontier_cut4_block blk_ex_VB4_4_Z3 4 DistinctData5.u_Z3_VB4_4
frontier_cut4_block blk_ex_VB4_5_Z3 5 DistinctData5.u_Z3_VB4_5
end DistinctCheckExZ3_VB
