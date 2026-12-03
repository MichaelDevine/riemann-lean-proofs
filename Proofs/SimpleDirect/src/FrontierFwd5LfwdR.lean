/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kernel verification of `LfwdS` projection on `wRFwd` (`DataR` only). -/
import FrontierFwd5DataR
import FrontierPriceFwd5
namespace FrontierFwd5LfwdR
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier318Finite (rationalTable toReal)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem lfwdR_chk : checkLfwdSDirect wRFwd lRFwd = true := by decide +kernel

theorem lfwdSR_ok :
    LfwdS (toReal (rationalTable (read wRFwd : Matrix N4 N4 ℤ) dFwd5)) =
      toReal (rationalTable (read lRFwd : Matrix N4 N4 ℤ) dFwd5) :=
  lfwdS_eq_of_check (by norm_num [dFwd5]) lfwdR_chk

#print axioms lfwdSR_ok
end
end FrontierFwd5LfwdR
