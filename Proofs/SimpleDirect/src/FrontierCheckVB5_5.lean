/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Direct strict radix-tree VB4 block shard `FrontierCheckVB5_5` (`s = 5`, Y and Z). -/
import Frontier580Data5
import FrontierPriceVB4
namespace FrontierCheckVB5_5
open FrontierPriceVB4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

frontier_cut4_block blk_VB4_5_Y 5 Frontier580Data5.u_VB4_5_Y
frontier_cut4_block blk_VB4_5_Z 5 Frontier580Data5.u_VB4_5_Z

#print axioms blk_VB4_5_Y
#print axioms blk_VB4_5_Z
end FrontierCheckVB5_5
