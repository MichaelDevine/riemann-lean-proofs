/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Upper-triangular row-slice partition check `[200, 285)` across `supPlan0..3` and `outPlan`. -/
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_Part3
open FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem slice3_bool :
    runPartSlice nSup0 nSup1 nSup2 nSup3 nOutCls 200 85
      supPlan0 supPlan1 supPlan2 supPlan3 outPlan = true := by decide +kernel

theorem part3_ok :
    ∀ i, 200 ≤ i → i < 285 →
      RowPartOK nSup0 nSup1 nSup2 nSup3 nOutCls supPlan0 supPlan1 supPlan2 supPlan3 outPlan i := by
  intro i hlo hhi
  have h := runPartSlice_ok (by omega : 200 + 85 ≤ 580) slice3_bool (i - 200) (by omega)
  rwa [show 200 + (i - 200) = i by omega] at h

#print axioms part3_ok
end
end FrontierCheckFwd5_Part3
