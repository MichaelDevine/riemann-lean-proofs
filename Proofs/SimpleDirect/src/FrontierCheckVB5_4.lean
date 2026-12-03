/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree VB4 block shard `FrontierCheckVB5_4` (`s = 4`, Y and Z). -/
import Frontier580Data5
import FrontierPriceVB4
namespace FrontierCheckVB5_4
open FrontierPriceVB4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_cut4_block blk_VB4_4_Y 4 Frontier580Data5.u_VB4_4_Y
frontier_cut4_block blk_VB4_4_Z 4 Frontier580Data5.u_VB4_4_Z

#print axioms blk_VB4_4_Y
#print axioms blk_VB4_4_Z
end FrontierCheckVB5_4
