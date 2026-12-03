-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ZenodoM20Gram
import ZenodoM20LocalData

namespace ZenodoM20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem localGram_verified :
    ∀ i j : Fin 21, localR i j * (localScale : ℚ) =
      (gramInt localWeights localFactor 21 i.val j.val : ℚ) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem local_nonneg : Nonneg localR :=
  nonneg_of_gram localR localScale localWeights localFactor
    (by decide +kernel) (by decide +kernel) localGram_verified

end ZenodoM20
