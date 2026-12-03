/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree VB4 block shard `FrontierCheckVB5_2` (`s = 2`, Y and Z). -/
import Frontier580Data5
import FrontierPriceVB4
namespace FrontierCheckVB5_2
open FrontierPriceVB4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_cut4_block blk_VB4_2_Y 2 Frontier580Data5.u_VB4_2_Y
frontier_cut4_block blk_VB4_2_Z 2 Frontier580Data5.u_VB4_2_Z

#print axioms blk_VB4_2_Y
#print axioms blk_VB4_2_Z
end FrontierCheckVB5_2
