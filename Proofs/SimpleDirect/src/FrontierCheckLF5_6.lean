/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree FHLF2/LF3 block shard `FrontierCheckLF5_6` (`FHLF2_7_Y`, `FHLF2_7_Z`). -/
import Frontier580Data5
import FrontierPriceLF4
namespace FrontierCheckLF5_6
open FrontierPriceLF4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_lf4_block blk_FHLF2_7_Y 1 (some 7) Frontier580Data5.u_FHLF2_7_Y
frontier_lf4_block blk_FHLF2_7_Z 2 (some 7) Frontier580Data5.u_FHLF2_7_Z

#print axioms blk_FHLF2_7_Y
#print axioms blk_FHLF2_7_Z
end FrontierCheckLF5_6
