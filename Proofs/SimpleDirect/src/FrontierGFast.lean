/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kernel-verified physical Gram table for the frozen 71.48799661% simple-zero certificate.
   Materializes the 146x146 cleared integer table gLit via frontier_trial and verifies all
   276 upper-triangular label blocks via exact 24x shift-stencils + 2D Pascal sweep + symmetry.
   Authoring model: Gemini 4 Neon (neon-gram). -/
import FrontierGFastPascal
import Frontier318CheckRows

namespace FrontierGFast
open FrontierGFastPascal

set_option maxRecDepth 100000 in
frontier_trial gLit := gRowsDef

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
frontier_rows pairChecks 276 (checkPair gLit)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
frontier_rows symChecks 146 (checkSymRow gLit)

theorem gm (i j : Fin 146) :
    ((FortyBoxArray.read gLit i j : ℤ) : ℚ) =
      (Frontier318Finite.gden : ℚ) * Frontier318Finite.qG i j :=
  provider_of_checks gLit pairChecks symChecks i j

#print axioms gm
end FrontierGFast
