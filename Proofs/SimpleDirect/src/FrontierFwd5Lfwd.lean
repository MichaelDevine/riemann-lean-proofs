/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Umbrella re-export of decoupled `LfwdS` projections (`FrontierFwd5LfwdR`, `FrontierFwd5LfwdS`). -/
import FrontierFwd5LfwdR
import FrontierFwd5LfwdS
namespace FrontierFwd5Lfwd
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier318Finite (rationalTable toReal)
open FortyBoxArray (read)

noncomputable section
theorem lfwdSR_ok :
    LfwdS (toReal (rationalTable (read wRFwd : Matrix N4 N4 ℤ) dFwd5)) =
      toReal (rationalTable (read lRFwd : Matrix N4 N4 ℤ) dFwd5) :=
  FrontierFwd5LfwdR.lfwdSR_ok

theorem lfwdSS_ok :
    LfwdS (toReal (rationalTable (read wStotFwd : Matrix N4 N4 ℤ) dFwd5)) =
      toReal (rationalTable (read lStotFwd : Matrix N4 N4 ℤ) dFwd5) :=
  FrontierFwd5LfwdS.lfwdSS_ok

#print axioms lfwdSR_ok
#print axioms lfwdSS_ok
end
end FrontierFwd5Lfwd
