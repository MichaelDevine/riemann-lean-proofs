/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree FHLF2/LF3 block shard `FrontierCheckLF5_2` (`FHLF2_3_Y`, `FHLF2_3_Z`). -/
import Frontier580Data5
import FrontierPriceLF4
namespace FrontierCheckLF5_2
open FrontierPriceLF4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_lf4_block blk_FHLF2_3_Y 1 (some 3) Frontier580Data5.u_FHLF2_3_Y
frontier_lf4_block blk_FHLF2_3_Z 2 (some 3) Frontier580Data5.u_FHLF2_3_Z

#print axioms blk_FHLF2_3_Y
#print axioms blk_FHLF2_3_Z
end FrontierCheckLF5_2
