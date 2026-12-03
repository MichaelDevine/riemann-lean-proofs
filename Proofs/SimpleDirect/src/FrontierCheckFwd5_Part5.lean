/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Upper-triangular row-slice partition check `[395, 580)` across `supPlan0..3` and `outPlan`. -/
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_Part5
open FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem slice5_bool :
    runPartSlice nSup0 nSup1 nSup2 nSup3 nOutCls 395 185
      supPlan0 supPlan1 supPlan2 supPlan3 outPlan = true := by decide +kernel

theorem part5_ok :
    ∀ i, 395 ≤ i → i < 580 →
      RowPartOK nSup0 nSup1 nSup2 nSup3 nOutCls supPlan0 supPlan1 supPlan2 supPlan3 outPlan i := by
  intro i hlo hhi
  have h := runPartSlice_ok (by omega : 395 + 185 ≤ 580) slice5_bool (i - 395) (by omega)
  rwa [show 395 + (i - 395) = i by omega] at h

#print axioms part5_ok
end
end FrontierCheckFwd5_Part5
