/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kernel verification of `LfwdS` projection on `wStotFwd` (`DataTot` only). -/
import FrontierFwd5DataTot
import FrontierPriceFwd5
namespace FrontierFwd5LfwdS
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier318Finite (rationalTable toReal)
open FortyBoxArray (read)

noncomputable section
theorem lfwdSS_chk : checkLfwdSDirect wStotFwd lStotFwd = true := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem lfwdSS_ok :
    LfwdS (toReal (rationalTable (read wStotFwd : Matrix N4 N4 ℤ) dFwd5)) =
      toReal (rationalTable (read lStotFwd : Matrix N4 N4 ℤ) dFwd5) :=
  lfwdS_eq_of_check (by norm_num [dFwd5]) lfwdSS_chk

#print axioms lfwdSS_ok
end
end FrontierFwd5LfwdS
