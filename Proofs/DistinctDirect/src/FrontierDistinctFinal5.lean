/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Targets for the two-window distinct-zero proof under RH (`FrontierDistinctFinal5`):
   - `distinctWindows5_6d`: under RH, `>= 85.7504%` (`857504 / 1000000`) floor
     on distinct nontrivial zeros `N_0^*(T, 2T]` and `N_0^*(0, T]`.
   - `distinctWindows5_10d`: under RH, `8575041244 / 10^10` floor in both windows.
   - `distinctWindows5_exact`: under RH, exact rational `releasedDistinctPrice5` floor.
   - `distinctWindows5_V0_exact`: separable `V = 0` sub-cone control (`releasedDistinctPrice5_noShort`). Apache-2.0. -/
import FrontierDistinctAssembly5
import DistinctData5
import DistinctBankCheck_ExY1
import DistinctBankCheck_ExZ2
import DistinctBankCheck_Z3
import DistinctBankCheck_Z4
import DistinctBankCheck_Z5
import DistinctLinYZ12
import DistinctLinZ3
import DistinctLinZ4
import DistinctLinZ5
import DistinctLinKMP5
import DistinctPos_P2
import DistinctPos_M1
import DistinctPos_P3
import DistinctPos_P4
import DistinctPos_P5
import DistinctPriceVM1
import DistinctPriceO5
import DistinctPriceC5
import DistinctPriceG5
import FrontierPriceCheckY5
import FrontierPriceCheckZ5
import FrontierFwd5CholPR
import FrontierFwd5CholQR1
import FrontierFwd5Classes
import FrontierFwd5Lfwd
import FrontierShort5Sum
import FrontierShortBridge5
import FrontierPriceLinZ5
import FrontierPriceLinY5
noncomputable section
namespace FrontierDistinctFinal5
open Distinct67 Frontier580 Frontier580Finite5 FrontierPriceTrial5 FrontierFwd5Data
open FrontierDistinctAssembly5 DistinctData5 DistinctTrial5 DistinctVM1Data
open FrontierShort5Sum FrontierShortBridge5

def DistinctWindowFloor (d : ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (d - ε) * (Zeta23.Ncount (a T) (b T) : ℝ) ≤ (Zeta23.N0star (a T) (b T) : ℝ)

theorem distinctWindows5_V0_exact (rh : RiemannHypothesis) :
    DistinctWindowFloor (releasedDistinctPrice5_noShort : ℝ) (fun T => T) (fun T => 2 * T) ∧
    DistinctWindowFloor (releasedDistinctPrice5_noShort : ℝ) (fun _ => 0) (fun T => T) :=
  windows_of_distinct5_tables rh
    extraY1Blocks extraZ2Blocks z3Blocks z4Blocks z5Blocks
    extraY1_admissible extraZ2_admissible z3Blocks_admissible z4Blocks_admissible z5Blocks_admissible
    Frontier580Data5.vInt146 symY5Blocks symZ5Blocks
    DistinctBankData_ExY1.sym_ExY1 DistinctBankData_ExZ2.sym_ExZ2
    DistinctBankData_Z3.sym_Z3 DistinctBankData_Z4.sym_Z4 DistinctBankData_Z5.sym_Z5
    sRFwd wRFwd lRFwd sSbaseFwd benSTotInt cutSTotInt wStotFwd lStotFwd
    tabY5 tabZ5 tabY1Dist tabZ2Dist tabZ3Dist tabZ4Dist tabZ5Dist
    tabP2Dist tabKDist tabM1Dist tabP3Dist tabP4Dist tabP5Dist tabVM1Dist tabVMV1Dist
    FrontierOFast4.oLit4 FrontierCFast5.cLit146 FrontierPriceG5.gLit5
    dot_ko5 dot_m1c5 dot_m1g5
    FrontierPriceCheckY5.symY5Blocks_eq FrontierPriceCheckZ5.symZ5Blocks_eq
    DistinctBankCheck_ExY1.sym_ExY1_eq DistinctBankCheck_ExZ2.sym_ExZ2_eq
    DistinctBankCheck_Z3.sym_Z3_eq DistinctBankCheck_Z4.sym_Z4_eq DistinctBankCheck_Z5.sym_Z5_eq
    FrontierFwd5Lfwd.lfwdSR_ok FrontierFwd5Lfwd.lfwdSS_ok
    FrontierPriceLinZ5.tabZ5_eq FrontierPriceLinY5.tabY5_eq
    DistinctLinYZ12.tabY1Dist_eq DistinctLinYZ12.tabZ2Dist_eq
    DistinctLinZ3.tabZ3Dist_eq DistinctLinZ4.tabZ4Dist_eq DistinctLinZ5.tabZ5Dist_eq
    DistinctLinKMP5.tabKDist_eq DistinctLinKMP5.tabM1Dist_eq
    DistinctLinKMP5.tabP3Dist_eq DistinctLinKMP5.tabP4Dist_eq DistinctLinKMP5.tabP5Dist_eq
    DistinctLinKMP5.tabKDist_sym DistinctLinKMP5.tabM1Dist_sym
    FrontierFwd5CholPR.hPR_nonneg FrontierFwd5CholQR1.hQR_nonneg
    (fun _ _ => 0) 0
    (fun w => by rw [Rat.cast_zero]; exact short_cone_reward_V0 w)
    FrontierFwd5Classes.supR_ok FrontierFwd5Classes.supS_ok FrontierFwd5Classes.out_ok
    DistinctPos_P2.tabP2Dist_posDef DistinctPos_M1.tabM1Dist_posDef
    DistinctPos_P3.tabP3Dist_posDef DistinctPos_P4.tabP4Dist_posDef DistinctPos_P5.tabP5Dist_posDef
    DistinctPriceVM1.tabVM1Dist_eq DistinctPriceVM1.tabVMV1Dist_eq
    FrontierOFast4.om4 FrontierCFast5.cm146 FrontierPriceG5.gm146
    DistinctPriceO5.frob_ko5_ok DistinctPriceC5.frob_m1c5_ok DistinctPriceG5.frob_m1g5_ok
    releasedDistinctPrice5_noShort
    (by norm_num [releasedDistinctPrice5_noShort, dot_ko5, dot_m1c5, dot_m1g5, denomDist5, denom5, oden4, vden5, cden4, gden4])
    (by norm_num [releasedDistinctPrice5_noShort, dot_ko5, dot_m1c5, dot_m1g5, denomDist5, denom5, oden4, vden5, cden4, gden4])
    (by simp [releasedDistinctPrice5_noShort])

theorem windows_of_le_releasedDistinctPrice5 (rh : RiemannHypothesis)
    (q : ℚ) (hq0 : (0 : ℚ) ≤ q) (hq1 : q ≤ 1) (hq : q ≤ releasedDistinctPrice5) :
    DistinctWindowFloor (q : ℝ) (fun T => T) (fun T => 2 * T) ∧
    DistinctWindowFloor (q : ℝ) (fun _ => 0) (fun T => T) := by
  have hDet := shortDetAll_ok rh
  obtain ⟨ρ, hrew⟩ := short_cone_reward_full
    ⟨shortBen1_ok rh, shortBen2_ok rh, shortBen3_ok rh, shortBen4_ok rh,
     hDet.1, hDet.2.1, hDet.2.2.1, hDet.2.2.2⟩
  exact windows_of_distinct5_tables rh
    extraY1Blocks extraZ2Blocks z3Blocks z4Blocks z5Blocks
    extraY1_admissible extraZ2_admissible z3Blocks_admissible z4Blocks_admissible z5Blocks_admissible
    Frontier580Data5.vInt146 symY5Blocks symZ5Blocks
    DistinctBankData_ExY1.sym_ExY1 DistinctBankData_ExZ2.sym_ExZ2
    DistinctBankData_Z3.sym_Z3 DistinctBankData_Z4.sym_Z4 DistinctBankData_Z5.sym_Z5
    sRFwd wRFwd lRFwd sSbaseFwd benSTotInt cutSTotInt wStotFwd lStotFwd
    tabY5 tabZ5 tabY1Dist tabZ2Dist tabZ3Dist tabZ4Dist tabZ5Dist
    tabP2Dist tabKDist tabM1Dist tabP3Dist tabP4Dist tabP5Dist tabVM1Dist tabVMV1Dist
    FrontierOFast4.oLit4 FrontierCFast5.cLit146 FrontierPriceG5.gLit5
    dot_ko5 dot_m1c5 dot_m1g5
    FrontierPriceCheckY5.symY5Blocks_eq FrontierPriceCheckZ5.symZ5Blocks_eq
    DistinctBankCheck_ExY1.sym_ExY1_eq DistinctBankCheck_ExZ2.sym_ExZ2_eq
    DistinctBankCheck_Z3.sym_Z3_eq DistinctBankCheck_Z4.sym_Z4_eq DistinctBankCheck_Z5.sym_Z5_eq
    FrontierFwd5Lfwd.lfwdSR_ok FrontierFwd5Lfwd.lfwdSS_ok
    FrontierPriceLinZ5.tabZ5_eq FrontierPriceLinY5.tabY5_eq
    DistinctLinYZ12.tabY1Dist_eq DistinctLinYZ12.tabZ2Dist_eq
    DistinctLinZ3.tabZ3Dist_eq DistinctLinZ4.tabZ4Dist_eq DistinctLinZ5.tabZ5Dist_eq
    DistinctLinKMP5.tabKDist_eq DistinctLinKMP5.tabM1Dist_eq
    DistinctLinKMP5.tabP3Dist_eq DistinctLinKMP5.tabP4Dist_eq DistinctLinKMP5.tabP5Dist_eq
    DistinctLinKMP5.tabKDist_sym DistinctLinKMP5.tabM1Dist_sym
    FrontierFwd5CholPR.hPR_nonneg FrontierFwd5CholQR1.hQR_nonneg
    ρ ((c_tot_num : ℚ) / (c_tot_den : ℚ))
    (fun w => by push_cast; exact hrew w)
    FrontierFwd5Classes.supR_ok FrontierFwd5Classes.supS_ok FrontierFwd5Classes.out_ok
    DistinctPos_P2.tabP2Dist_posDef DistinctPos_M1.tabM1Dist_posDef
    DistinctPos_P3.tabP3Dist_posDef DistinctPos_P4.tabP4Dist_posDef DistinctPos_P5.tabP5Dist_posDef
    DistinctPriceVM1.tabVM1Dist_eq DistinctPriceVM1.tabVMV1Dist_eq
    FrontierOFast4.om4 FrontierCFast5.cm146 FrontierPriceG5.gm146
    DistinctPriceO5.frob_ko5_ok DistinctPriceC5.frob_m1c5_ok DistinctPriceG5.frob_m1g5_ok
    q hq0 hq1 (by simpa [releasedDistinctPrice5, releasedDistinctPrice5_noShort] using hq)

theorem distinctWindows5_6d (rh : RiemannHypothesis) :
    ((∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        ((857504 / 1000000 : ℝ) - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ (Zeta23.N0star T (2 * T) : ℝ)) ∧
     (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        ((857504 / 1000000 : ℝ) - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ (Zeta23.N0star 0 T : ℝ))) := by
  have h := windows_of_le_releasedDistinctPrice5 rh targetDistinct5_6d
    (by norm_num [targetDistinct5_6d]) (by norm_num [targetDistinct5_6d]) targetDistinct5_6d_le
  have hcast : (targetDistinct5_6d : ℝ) = 857504 / 1000000 := by norm_num [targetDistinct5_6d]
  rwa [hcast] at h

theorem distinctWindows5_10d (rh : RiemannHypothesis) :
    ((∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        ((8575041244 / 10000000000 : ℝ) - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ (Zeta23.N0star T (2 * T) : ℝ)) ∧
     (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        ((8575041244 / 10000000000 : ℝ) - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ (Zeta23.N0star 0 T : ℝ))) := by
  have h := windows_of_le_releasedDistinctPrice5 rh targetDistinct5_10d
    (by norm_num [targetDistinct5_10d]) (by norm_num [targetDistinct5_10d]) targetDistinct5_10d_le
  have hcast : (targetDistinct5_10d : ℝ) = 8575041244 / 10000000000 := by norm_num [targetDistinct5_10d]
  rwa [hcast] at h

theorem distinctWindows5_exact (rh : RiemannHypothesis) :
    DistinctWindowFloor (releasedDistinctPrice5 : ℝ) (fun T => T) (fun T => 2 * T) ∧
    DistinctWindowFloor (releasedDistinctPrice5 : ℝ) (fun _ => 0) (fun T => T) :=
  windows_of_le_releasedDistinctPrice5 rh releasedDistinctPrice5
    (by norm_num [releasedDistinctPrice5, releasedDistinctPrice5_noShort, dot_ko5, dot_m1c5, dot_m1g5, denomDist5, denom5, oden4, vden5, cden4, gden4, c_tot_num, c_tot_den])
    (by norm_num [releasedDistinctPrice5, releasedDistinctPrice5_noShort, dot_ko5, dot_m1c5, dot_m1g5, denomDist5, denom5, oden4, vden5, cden4, gden4, c_tot_num, c_tot_den])
    le_rfl

#print axioms distinctWindows5_6d
#print axioms distinctWindows5_10d
#print axioms distinctWindows5_exact
#print axioms distinctWindows5_V0_exact
end FrontierDistinctFinal5
end
