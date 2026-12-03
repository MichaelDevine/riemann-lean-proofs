-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ZenodoM20Gram
import ZenodoM20GlobalData

namespace ZenodoM20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem globalGram_verified :
    ∀ i j : Fin 33, globalR i j * (globalScale : ℚ) =
      (gramInt globalWeights globalFactor 33 i.val j.val : ℚ) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem global_nonneg : Nonneg globalR :=
  nonneg_of_gram globalR globalScale globalWeights globalFactor
    (by decide +kernel) (by decide +kernel) globalGram_verified

end ZenodoM20
