-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ZenodoM20Gram
import ZenodoM20ImagData

namespace ZenodoM20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem imagGram_verified :
    ∀ i j : Fin 32, imagQ i j * (imagScale : ℚ) =
      (gramInt imagWeights imagFactor 32 i.val j.val : ℚ) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem imag_nonneg : Nonneg imagQ :=
  nonneg_of_gram imagQ imagScale imagWeights imagFactor
    (by decide +kernel) (by decide +kernel) imagGram_verified

end ZenodoM20
