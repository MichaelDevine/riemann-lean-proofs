/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Upper-triangular row-slice partition check `[0, 60)` across `supPlan0..3` and `outPlan`. -/
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_Part0
open FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem slice0_bool :
    runPartSlice nSup0 nSup1 nSup2 nSup3 nOutCls 0 60
      supPlan0 supPlan1 supPlan2 supPlan3 outPlan = true := by decide +kernel

theorem part0_ok :
    ∀ i, 0 ≤ i → i < 60 →
      RowPartOK nSup0 nSup1 nSup2 nSup3 nOutCls supPlan0 supPlan1 supPlan2 supPlan3 outPlan i := by
  intro i hlo hhi
  have h := runPartSlice_ok (by omega : 0 + 60 ≤ 580) slice0_bool (i - 0) (by omega)
  rwa [show 0 + (i - 0) = i by omega] at h

#print axioms part0_ok
end
end FrontierCheckFwd5_Part0
