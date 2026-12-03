/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Upper-triangular row-slice partition check `[125, 200)` across `supPlan0..3` and `outPlan`. -/
import FrontierFwd5Plans
import FrontierPriceFwd5
namespace FrontierCheckFwd5_Part2
open FrontierFwd5Plans FrontierPriceFwd5

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem slice2_bool :
    runPartSlice nSup0 nSup1 nSup2 nSup3 nOutCls 125 75
      supPlan0 supPlan1 supPlan2 supPlan3 outPlan = true := by decide +kernel

theorem part2_ok :
    ∀ i, 125 ≤ i → i < 200 →
      RowPartOK nSup0 nSup1 nSup2 nSup3 nOutCls supPlan0 supPlan1 supPlan2 supPlan3 outPlan i := by
  intro i hlo hhi
  have h := runPartSlice_ok (by omega : 125 + 75 ≤ 580) slice2_bool (i - 125) (by omega)
  rwa [show 125 + (i - 125) = i by omega] at h

#print axioms part2_ok
end
end FrontierCheckFwd5_Part2
