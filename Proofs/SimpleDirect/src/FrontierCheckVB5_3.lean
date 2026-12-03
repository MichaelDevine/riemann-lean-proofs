/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree VB4 block shard `FrontierCheckVB5_3` (`s = 3`, Y and Z). -/
import Frontier580Data5
import FrontierPriceVB4
namespace FrontierCheckVB5_3
open FrontierPriceVB4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_cut4_block blk_VB4_3_Y 3 Frontier580Data5.u_VB4_3_Y
frontier_cut4_block blk_VB4_3_Z 3 Frontier580Data5.u_VB4_3_Z

#print axioms blk_VB4_3_Y
#print axioms blk_VB4_3_Z
end FrontierCheckVB5_3
