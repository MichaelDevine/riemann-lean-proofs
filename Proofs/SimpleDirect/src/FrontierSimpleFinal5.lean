/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Closed unconditional RH-only both-window simple-zero theorems for Stage 2 Option 5 (`W = 580, K' = 146`):
   - `simpleWindows5_12d`: unconditional RH-only `>= 71.5007664286%` (`715007664286 / 10^12`) floor
     in both dyadic `(T, 2T]` and cumulative `(0, T]` height windows.
   - `simpleWindows5_16d`: unconditional RH-only `7150076642864270 / 10^16` floor in both windows.
   - `simpleWindows5_exact`: unconditional RH-only exact rational `releasedPrice5` floor in both windows.
   - `simpleWindows5_V0_12d` / `simpleWindows5_V0_exact`: separable `V = 0` sub-cone control (`>= 71.5007664131%`). -/
import FrontierPriceAssembly5
import FrontierPriceCheckY5
import FrontierPriceCheckZ5
import FrontierFwd5CholPR
import FrontierFwd5CholQR1
import FrontierFwd5Classes
import FrontierFwd5Lfwd
import FrontierShort5Sum
import FrontierShortBridge5
import FrontierPriceRP5
import FrontierPricePositivity5
import FrontierPriceLinZ5
import FrontierPriceLinY5
import FrontierPriceLinNM5
import FrontierPriceO5
import FrontierPriceC5
import FrontierPriceG5
noncomputable section
namespace FrontierSimpleFinal5
open Distinct67 Frontier580 Frontier580Finite5 FrontierPriceTrial5 FrontierFwd5Data
open FrontierPriceAssembly5 FrontierShort5Sum FrontierShortBridge5

theorem simpleWindows5_V0_exact (rh : RiemannHypothesis) :
    MarkedSimpleWindows.WindowFloor (releasedPrice5_noShort : ℝ) id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor (releasedPrice5_noShort : ℝ) (fun _ => 0) id :=
  windows_of_reward5_tables rh
    Frontier580Data5.vInt146 symY5Blocks symZ5Blocks
    sRFwd wRFwd lRFwd sSbaseFwd benSTotInt cutSTotInt wStotFwd lStotFwd
    tabZ5 tabY5 tabP5 tabN5 tabM5 FrontierPriceVM5.tabVM5 FrontierPriceVM5.tabVMV5
    FrontierOFast4.oLit4 FrontierCFast5.cLit146 FrontierPriceG5.gLit5
    FrontierPriceCheckY5.symY5Blocks_eq FrontierPriceCheckZ5.symZ5Blocks_eq
    FrontierFwd5Lfwd.lfwdSR_ok FrontierFwd5Lfwd.lfwdSS_ok
    FrontierPriceLinZ5.tabZ5_eq FrontierPriceLinY5.tabY5_eq
    FrontierPriceLinNM5.tabN5_eq FrontierPriceLinNM5.tabM5_eq
    FrontierPriceLinNM5.tabN5_sym FrontierPriceLinNM5.tabM5_sym
    FrontierFwd5CholPR.hPR_nonneg FrontierFwd5CholQR1.hQR_nonneg
    (fun _ _ => 0) 0
    (fun w => by rw [Rat.cast_zero]; exact short_cone_reward_V0 w)
    FrontierFwd5Classes.supR_ok FrontierFwd5Classes.supS_ok FrontierFwd5Classes.out_ok
    FrontierPriceRP5.tabP5_psd FrontierPricePositivity5.tabM5_posDef
    FrontierPriceVM5.tabVM5_eq FrontierPriceVM5.tabVMV5_eq
    FrontierOFast4.om4 FrontierCFast5.cm146 FrontierPriceG5.gm146
    FrontierPriceO5.frob_no5_ok FrontierPriceC5.frob_mc5_ok FrontierPriceG5.frob_mg5_ok
    releasedPrice5_noShort
    (by norm_num [releasedPrice5_noShort, dot_no5, dot_mc5, dot_mg5, den_no5, den_mc5, den_mg5])
    (by norm_num [releasedPrice5_noShort, dot_no5, dot_mc5, dot_mg5, den_no5, den_mc5, den_mg5])
    (by norm_num)

theorem simpleWindows5_V0_12d (rh : RiemannHypothesis) :
    MarkedSimpleWindows.WindowFloor (715007664131 / 1000000000000) id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor (715007664131 / 1000000000000) (fun _ => 0) id := by
  have h := windows_of_reward5_tables rh
    Frontier580Data5.vInt146 symY5Blocks symZ5Blocks
    sRFwd wRFwd lRFwd sSbaseFwd benSTotInt cutSTotInt wStotFwd lStotFwd
    tabZ5 tabY5 tabP5 tabN5 tabM5 FrontierPriceVM5.tabVM5 FrontierPriceVM5.tabVMV5
    FrontierOFast4.oLit4 FrontierCFast5.cLit146 FrontierPriceG5.gLit5
    FrontierPriceCheckY5.symY5Blocks_eq FrontierPriceCheckZ5.symZ5Blocks_eq
    FrontierFwd5Lfwd.lfwdSR_ok FrontierFwd5Lfwd.lfwdSS_ok
    FrontierPriceLinZ5.tabZ5_eq FrontierPriceLinY5.tabY5_eq
    FrontierPriceLinNM5.tabN5_eq FrontierPriceLinNM5.tabM5_eq
    FrontierPriceLinNM5.tabN5_sym FrontierPriceLinNM5.tabM5_sym
    FrontierFwd5CholPR.hPR_nonneg FrontierFwd5CholQR1.hQR_nonneg
    (fun _ _ => 0) 0
    (fun w => by rw [Rat.cast_zero]; exact short_cone_reward_V0 w)
    FrontierFwd5Classes.supR_ok FrontierFwd5Classes.supS_ok FrontierFwd5Classes.out_ok
    FrontierPriceRP5.tabP5_psd FrontierPricePositivity5.tabM5_posDef
    FrontierPriceVM5.tabVM5_eq FrontierPriceVM5.tabVMV5_eq
    FrontierOFast4.om4 FrontierCFast5.cm146 FrontierPriceG5.gm146
    FrontierPriceO5.frob_no5_ok FrontierPriceC5.frob_mc5_ok FrontierPriceG5.frob_mg5_ok
    target5_noShort_12d
    (by norm_num [target5_noShort_12d])
    (by norm_num [target5_noShort_12d])
    (by simpa using target5_noShort_12d_le)
  have hcast : (target5_noShort_12d : ℝ) = 715007664131 / 1000000000000 := by norm_num [target5_noShort_12d]
  rwa [hcast] at h

theorem windows_of_le_releasedPrice5 (rh : RiemannHypothesis)
    (q : ℚ) (hq0 : (0 : ℚ) ≤ q) (hq1 : q ≤ 1) (hq : q ≤ releasedPrice5) :
    MarkedSimpleWindows.WindowFloor (q : ℝ) id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor (q : ℝ) (fun _ => 0) id := by
  have hDet := shortDetAll_ok rh
  obtain ⟨ρ, hrew⟩ := short_cone_reward_full
    ⟨shortBen1_ok rh, shortBen2_ok rh, shortBen3_ok rh, shortBen4_ok rh,
     hDet.1, hDet.2.1, hDet.2.2.1, hDet.2.2.2⟩
  exact windows_of_reward5_tables rh
    Frontier580Data5.vInt146 symY5Blocks symZ5Blocks
    sRFwd wRFwd lRFwd sSbaseFwd benSTotInt cutSTotInt wStotFwd lStotFwd
    tabZ5 tabY5 tabP5 tabN5 tabM5 FrontierPriceVM5.tabVM5 FrontierPriceVM5.tabVMV5
    FrontierOFast4.oLit4 FrontierCFast5.cLit146 FrontierPriceG5.gLit5
    FrontierPriceCheckY5.symY5Blocks_eq FrontierPriceCheckZ5.symZ5Blocks_eq
    FrontierFwd5Lfwd.lfwdSR_ok FrontierFwd5Lfwd.lfwdSS_ok
    FrontierPriceLinZ5.tabZ5_eq FrontierPriceLinY5.tabY5_eq
    FrontierPriceLinNM5.tabN5_eq FrontierPriceLinNM5.tabM5_eq
    FrontierPriceLinNM5.tabN5_sym FrontierPriceLinNM5.tabM5_sym
    FrontierFwd5CholPR.hPR_nonneg FrontierFwd5CholQR1.hQR_nonneg
    ρ ((c_tot_num : ℚ) / (c_tot_den : ℚ))
    (fun w => by push_cast; exact hrew w)
    FrontierFwd5Classes.supR_ok FrontierFwd5Classes.supS_ok FrontierFwd5Classes.out_ok
    FrontierPriceRP5.tabP5_psd FrontierPricePositivity5.tabM5_posDef
    FrontierPriceVM5.tabVM5_eq FrontierPriceVM5.tabVMV5_eq
    FrontierOFast4.om4 FrontierCFast5.cm146 FrontierPriceG5.gm146
    FrontierPriceO5.frob_no5_ok FrontierPriceC5.frob_mc5_ok FrontierPriceG5.frob_mg5_ok
    q hq0 hq1 (by simpa [releasedPrice5] using hq)

theorem simpleWindows5_12d (rh : RiemannHypothesis) :
    MarkedSimpleWindows.WindowFloor (715007664286 / 1000000000000) id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor (715007664286 / 1000000000000) (fun _ => 0) id := by
  have h := windows_of_le_releasedPrice5 rh target5_12d
    (by norm_num [target5_12d]) (by norm_num [target5_12d]) target5_12d_le
  have hcast : (target5_12d : ℝ) = 715007664286 / 1000000000000 := by norm_num [target5_12d]
  rwa [hcast] at h

theorem simpleWindows5_16d (rh : RiemannHypothesis) :
    MarkedSimpleWindows.WindowFloor (7150076642864270 / 10000000000000000) id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor (7150076642864270 / 10000000000000000) (fun _ => 0) id := by
  have h := windows_of_le_releasedPrice5 rh target5_16d
    (by norm_num [target5_16d]) (by norm_num [target5_16d]) target5_16d_le
  have hcast : (target5_16d : ℝ) = 7150076642864270 / 10000000000000000 := by norm_num [target5_16d]
  rwa [hcast] at h

theorem simpleWindows5_exact (rh : RiemannHypothesis) :
    MarkedSimpleWindows.WindowFloor (releasedPrice5 : ℝ) id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor (releasedPrice5 : ℝ) (fun _ => 0) id :=
  windows_of_le_releasedPrice5 rh releasedPrice5
    (by norm_num [releasedPrice5, releasedPrice5_noShort, dot_no5, dot_mc5, dot_mg5, den_no5, den_mc5, den_mg5, c_tot_num, c_tot_den])
    (by norm_num [releasedPrice5, releasedPrice5_noShort, dot_no5, dot_mc5, dot_mg5, den_no5, den_mc5, den_mg5, c_tot_num, c_tot_den])
    le_rfl

#print axioms simpleWindows5_12d
#print axioms simpleWindows5_16d
#print axioms simpleWindows5_exact
#print axioms simpleWindows5_V0_12d
#print axioms simpleWindows5_V0_exact
end FrontierSimpleFinal5
end
