/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Extra `VB4` blocks for multiplicity stratum `m = 4`. Apache-2.0. -/
import DistinctData5
import FrontierPriceVB4
set_option Elab.async false
namespace DistinctCheckExZ4_VB
open FrontierPriceVB4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_cut4_block blk_ex_VB4_3_Z4 3 DistinctData5.u_Z4_VB4_3
frontier_cut4_block blk_ex_VB4_4_Z4 4 DistinctData5.u_Z4_VB4_4
frontier_cut4_block blk_ex_VB4_5_Z4 5 DistinctData5.u_Z4_VB4_5
end DistinctCheckExZ4_VB
