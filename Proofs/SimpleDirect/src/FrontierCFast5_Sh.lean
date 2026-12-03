/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Shared-word truncation table verification (`shTabLit4`, `214 x 178`) for `FrontierCFast5`. -/
import FrontierCFast5_Sh_0
import FrontierCFast5_Sh_1
import FrontierCFast5_Sh_2
import FrontierCFast5_Sh_3
import FrontierCFast5_Sh_4
import FrontierCFast5_Sh_5
import FrontierCFast5Data
namespace FrontierCFast5_Sh
open Frontier318Linear FrontierCLeftMany FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem sh4B0 : checkShBatch4 0 36 = true := FrontierCFast5_ShParts.sh4B0
theorem sh4B1 : checkShBatch4 36 36 = true := FrontierCFast5_ShParts.sh4B1
theorem sh4B2 : checkShBatch4 72 36 = true := FrontierCFast5_ShParts.sh4B2
theorem sh4B3 : checkShBatch4 108 36 = true := FrontierCFast5_ShParts.sh4B3
theorem sh4B4 : checkShBatch4 144 36 = true := FrontierCFast5_ShParts.sh4B4
theorem sh4B5 : checkShBatch4 180 34 = true := FrontierCFast5_ShParts.sh4B5
theorem slotIdx_lt_sh4 :
    (List.range 146).all (fun i =>
      (List.range 7).all (fun t =>
        decide ((item (row slotIdxManyLit i) t).toNat < 256))) = true := by decide +kernel
theorem shTab4_size : shTabLit4.size = 214 := by decide +kernel
end
end FrontierCFast5_Sh
