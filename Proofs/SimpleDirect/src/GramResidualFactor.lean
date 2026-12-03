/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramActualMaskedSS
import GramTupleEulerProduct
import GramPhysicalOuterIntegral

open scoped BigOperators Nat Real
open BHB.MTP
open Classical
noncomputable section
namespace FortyBoxGram
open Physical

def patternFactor (P Q : ℕ) (D : Finset ℕ) (e α ν β w : ℂ) : ℂ :=
  ∏ p ∈ P.primeFactors ∪ Q.primeFactors,
    localExact (1/((p:ℝ)-1)) (tfac e α ν β p) (-((p:ℂ)^(-(e+w)))) (-taup e α ν β w p)
      (primeRole D P.primeFactors Q.primeFactors p)/(p:ℂ)

def averagedTerm (i j : ℕ) (y : ℝ) (e α ν β w : ℂ) (P Q : ℕ) : ℂ :=
  let S := P.primeFactors ∪ Q.primeFactors
  let A := Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap i) (Real.log y) (e+w)
  let B := Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) (Real.log y) e α ν β w
  (monoNorm i*monoNorm j:ℂ)*(∑ D ∈ S.powerset, patternFactor P Q D e α ν β w *
    endpointIntegral y (carrier D) (maskedFresh P D) (maskedFresh Q D) A B)

theorem maskedTerm_factor (i j : ℕ) (y : ℝ) (e α ν β w : ℂ) (P Q : ℕ) :
    let S := P.primeFactors ∪ Q.primeFactors
    let A := Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap i) (Real.log y) (e+w)
    let B := Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) (Real.log y) e α ν β w
    maskedTerm i j y e α ν β w P Q =
      (monoNorm i*monoNorm j:ℂ)*(∑ D ∈ S.powerset, patternFactor P Q D e α ν β w *
        residualOuter y (carrier D) (maskedFresh P D) (maskedFresh Q D) S e α ν β A B) := by
  dsimp only [maskedTerm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  unfold patternFactor
  rw [←pattern_euler_product P Q D (Finset.mem_powerset.mp hD) e α ν β
    (fun p => -((p:ℂ)^(-(e+w)))) (fun p => -taup e α ν β w p)]
  simp only [residualOuter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [maskedPayload,cutAt,leftLogProfile,rightLogProfile]
  split_ifs <;> ring

private theorem maskedFresh_pos (P : ℕ) (D : Finset ℕ) : 0 < maskedFresh P D :=
  carrier_pos (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)

/-- Aggregate over all masks at every fixed joint tuple; the right-hand
side separates the ordinary prime mass and the one-extra-denominator mass
to which the dimension-uniform estimates apply. -/
theorem physical_pattern_integral :
    ∃ C K M : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ M ∧ ∀ {y ρ : ℝ}, 0 < y → 1 ≤ Real.log y →
    0 < ρ → ρ*Real.log y ≤ 1/100 →
    ∀ e α ν β w : ℂ, ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
    ∀ i j P Q : ℕ, let S := P.primeFactors ∪ Q.primeFactors
    let l := Real.log y
    ‖maskedTerm i j y e α ν β w P Q - averagedTerm i j y e α ν β w P Q‖ ≤
    (monoNorm i*monoNorm j)*(∑ D ∈ S.powerset, ‖patternFactor P Q D e α ν β w‖)*
      (C/l^2+(K/l^2)*(M+l)*(∑ p ∈ S, 1/((p:ℝ)-1))) := by
  obtain ⟨C,K,M,hC,hK,hM,h⟩ := physical_residual_integral
  refine ⟨C,K,M,hC,hK,hM,?_⟩
  intro y ρ hy hl hρ hρl e α ν β w he hα hν hβ hw i j P Q
  let S := P.primeFactors ∪ Q.primeFactors
  let err := C/(Real.log y)^2+(K/(Real.log y)^2)*(M+Real.log y)*(∑ p ∈ S, 1/((p:ℝ)-1))
  have hpr (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases Finset.mem_union.mp hp with h|h <;> exact Nat.prime_of_mem_primeFactors h
  let A := Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap i) (Real.log y) (e+w)
  let B := Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) (Real.log y) e α ν β w
  let X := fun D => residualOuter y (carrier D) (maskedFresh P D) (maskedFresh Q D) S e α ν β A B
  let Y := fun D => endpointIntegral y (carrier D) (maskedFresh P D) (maskedFresh Q D) A B
  let f := fun D => patternFactor P Q D e α ν β w
  have herr (D : Finset ℕ) (hD : D ∈ S.powerset) : ‖X D-Y D‖ ≤ err :=
    h hy hl hρ hρl e α ν β w he hα hν hβ hw _ _ _
      (carrier_pos (fun p hp => hpr p (Finset.mem_powerset.mp hD hp)))
      (maskedFresh_pos P D) (maskedFresh_pos Q D) S hpr (Distinct67.WPC.monoTap i) (Distinct67.WPC.monoTap j)
  have nm (k : ℕ) : ‖(monoNorm k:ℂ)‖=monoNorm k := Complex.norm_of_nonneg (sq_nonneg _)
  rw [maskedTerm_factor]
  change ‖(monoNorm i*monoNorm j:ℂ)*(∑ D ∈ S.powerset, f D*X D) -
    (monoNorm i*monoNorm j:ℂ)*(∑ D ∈ S.powerset, f D*Y D)‖ ≤
    (monoNorm i*monoNorm j)*(∑ D ∈ S.powerset, ‖f D‖)*err
  rw [←mul_sub,norm_mul,norm_mul,nm,nm,←Finset.sum_sub_distrib]
  rw [mul_assoc (monoNorm i*monoNorm j) (∑ D ∈ S.powerset, ‖f D‖),Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun D hD => ?_)
  rw [←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (herr D hD) (norm_nonneg _)

end FortyBoxGram
end
