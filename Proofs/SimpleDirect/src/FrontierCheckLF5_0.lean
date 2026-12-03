/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree FHLF2/LF3 block shard `FrontierCheckLF5_0` (`FHLF2_1_Y`, `FHLF2_1_Z`). -/
import Frontier580Data5
import FrontierPriceLF4
namespace FrontierCheckLF5_0
open FrontierPriceLF4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_lf4_block blk_FHLF2_1_Y 1 (some 1) Frontier580Data5.u_FHLF2_1_Y
frontier_lf4_block blk_FHLF2_1_Z 2 (some 1) Frontier580Data5.u_FHLF2_1_Z

#print axioms blk_FHLF2_1_Y
#print axioms blk_FHLF2_1_Z
end FrontierCheckLF5_0
