/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree FHLF2/LF3 block shard `FrontierCheckLF5_9` (`LF3_Y`, `LF3_Z`). -/
import Frontier580Data5
import FrontierPriceLF4
namespace FrontierCheckLF5_9
open FrontierPriceLF4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_lf4_block blk_LF3_Y 1 none Frontier580Data5.u_LF3_Y
frontier_lf4_block blk_LF3_Z 2 none Frontier580Data5.u_LF3_Z

#print axioms blk_LF3_Y
#print axioms blk_LF3_Z
end FrontierCheckLF5_9
