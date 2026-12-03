/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Upper-triangular row-slice partition check `[285, 395)` across `supPlan0..3` and `outPlan`. -/
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_Part4
open FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem slice4_bool :
    runPartSlice nSup0 nSup1 nSup2 nSup3 nOutCls 285 110
      supPlan0 supPlan1 supPlan2 supPlan3 outPlan = true := by decide +kernel

theorem part4_ok :
    ∀ i, 285 ≤ i → i < 395 →
      RowPartOK nSup0 nSup1 nSup2 nSup3 nOutCls supPlan0 supPlan1 supPlan2 supPlan3 outPlan i := by
  intro i hlo hhi
  have h := runPartSlice_ok (by omega : 285 + 110 ≤ 580) slice4_bool (i - 285) (by omega)
  rwa [show 285 + (i - 285) = i by omega] at h

#print axioms part4_ok
end
end FrontierCheckFwd5_Part4
