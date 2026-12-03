/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMarkedProfileSize

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open Complex BHB.MTP
noncomputable section
namespace FortyBoxGram
open FortyBoxMarked

private theorem product_error {a q A Q : ℂ} {ea eq mass K : ℝ}
    (hk : 0 ≤ K) (he : 0 ≤ ea) (hf : 0 ≤ eq) (hm : 0 ≤ mass)
    (da : ‖a-A‖ ≤ K*ea) (dq : ‖q-Q‖ ≤ K*eq)
    (sa : ‖A‖ ≤ K*mass) (sq : ‖Q‖ ≤ K*mass) :
    ‖a*q-A*Q‖ ≤ K^2*(mass*(ea+eq)+ea*eq) := by
  rw [show a*q-A*Q = (a-A)*Q+A*(q-Q)+(a-A)*(q-Q) by ring]
  have h1 := mul_le_mul da sq (norm_nonneg _) (mul_nonneg hk he)
  have h2 := mul_le_mul sa dq (norm_nonneg _) (mul_nonneg hk hm)
  have h3 := mul_le_mul da dq (norm_nonneg _) (mul_nonneg hk he)
  calc _ ≤ (‖(a-A)*Q‖+‖A*(q-Q)‖)+‖(a-A)*(q-Q)‖ :=
             (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
       _ ≤ (K*ea*(K*mass)+(K*mass)*(K*eq))+K*ea*(K*eq) := by
             simpa only [norm_mul] using (add_le_add (add_le_add h1 h2) h3)
       _ = _ := by ring

/-- The error of replacing the two marked coprime sums jointly in the
entire physical Ramanujan diagonal is O(log(y)^(-2)), for two independent
tapers. This is uniform over all five complex shifts on the closed domain. -/
theorem marked_diagonal_replacement (hRH : RiemannHypothesis) (i j : ℕ) :
    ∃ C Y : ℝ, 0 ≤ C ∧ ∀ {y L ρ : ℝ}, Y ≤ y → 1 ≤ Real.log y → Real.log y ≤ L →
      0 < ρ → ρ*Real.log y ≤ 1/100 →
      ∀ (e α ν β w : ℂ), ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
      ∀ l r : Label,
      let C₁ := aWeight (e+w)
      let C₂ := qWeight (taup e α ν β w)
      let a := cutSum y C₁ (fun k => monoTaper i y k*(l.weight L k:ℂ))
      let q := cutSum y C₂ (fun k => monoTaper j y k*(r.weight L k:ℂ))
      let A := markProfile l y L (phaseCoeff C₁) (baseA i y (e+w))
      let Q := markProfile r y L (phaseCoeff C₂) (baseQ j y e α ν β w)
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n:ℂ)^2*psiN e α ν β n*(a n*q n-A n*Q n)‖
 ≤ C/Real.log y^2 := by
  obtain ⟨K₁,Y₁,h1,k1⟩ := physical_marked_coprime_asymptotic hRH i
  obtain ⟨K₂,Y₂,h2,k2⟩ := physical_marked_coprime_asymptotic hRH j
  obtain ⟨S₁,hs1,s1⟩ := physical_profile_sizes i
  obtain ⟨S₂,hs2,s2⟩ := physical_profile_sizes j
  obtain ⟨Ce,Ye,hCe,ee⟩ := error_sum
  obtain ⟨Yp,pp⟩ := norm_psiN_le
  let K := K₁+K₂+S₁+S₂
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hK₁ : K₁ ≤ K := by dsimp [K]; linarith
  have hK₂ : K₂ ≤ K := by dsimp [K]; linarith
  have hS₁ : S₁ ≤ K := by dsimp [K]; linarith
  have hS₂ : S₂ ≤ K := by dsimp [K]; linarith
  refine ⟨K^2*Ce,max (max Y₁ Y₂) (max Ye (max Yp 1)),by positivity,?_⟩
  intro y L ρ hY hy hL hρ hρl e α ν β w he hα hν hβ hw l r
  simp only [max_le_iff] at hY
  let a := cutSum y (aWeight (e+w)) (fun k => monoTaper i y k*(l.weight L k:ℂ))
  let q := cutSum y (qWeight (taup e α ν β w)) (fun k => monoTaper j y k*(r.weight L k:ℂ))
  let A := markProfile l y L (phaseCoeff (aWeight (e+w))) (baseA i y (e+w))
  let Q := markProfile r y L (phaseCoeff (qWeight (taup e α ν β w))) (baseQ j y e α ν β w)
  let E := fun n : ℕ => (μ n:ℝ)^2*(BHB.MT.pprod (fun p => 1/(p:ℝ)) n/n)*
    ((n:ℝ)/φ n*(errA y n+errQ y ρ n)/Real.log y+errA y n*errQ y ρ n)
  have hl0 : 0 < Real.log y := by linarith
  have hpnt (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊y⌋₊) :
      ‖(μ n:ℂ)^2*psiN e α ν β n*(a n*q n-A n*Q n)‖ ≤ K^2*E n := by
    obtain ⟨hn1,hnN⟩ := Finset.mem_Icc.mp hn
    have hny : (n:ℝ) ≤ y := (Nat.cast_le.mpr hnN).trans
      (Nat.floor_le (zero_le_one.trans hY.2.2.2))
    have hEA := SN.errA_nonneg hY.2.2.2 n
    have hEQ := hEA.trans (SN.errA_le_errQ hY.2.2.2 hρ.le n)
    have hM : 0 ≤ profileMass y n := div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hl0.le
    by_cases hsq : Squarefree n
    swap
    · simp [E,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    have hdx := (k1 hY.1.1 hy hL hρ hρl e α ν β w he hα hν hβ hw l n hn1 hny).1
    have hdy := (k2 hY.1.2 hy hL hρ hρl e α ν β w he hα hν hβ hw r n hn1 hny).2
    have hsx := (s1 hy hL hρ hρl e α ν β w he hα hν hβ hw l n hn1 hny).1
    have hsy := (s2 hy hL hρ hρl e α ν β w he hα hν hβ hw r n hn1 hny).2
    have hprod := product_error hk hEA hEQ hM
      (hdx.trans (mul_le_mul_of_nonneg_right hK₁ hEA))
      (hdy.trans (mul_le_mul_of_nonneg_right hK₂ hEQ))
      (hsx.trans (mul_le_mul_of_nonneg_right hS₁ hM))
      (hsy.trans (mul_le_mul_of_nonneg_right hS₂ hM))
    have hψ := pp y hY.2.2.1 ρ hρ hρl e α ν β he hα hν hβ n hsq hny
    have hmn : ‖(μ n:ℂ)^2‖=(μ n:ℝ)^2 := by rw [norm_pow,Complex.norm_intCast,sq_abs]
    rw [norm_mul,norm_mul,hmn]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hψ (sq_nonneg _)) hprod (norm_nonneg _)
      (mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans hψ))).trans_eq ?_
    dsimp only [E,profileMass]
    ring
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, K^2*E n := Finset.sum_le_sum hpnt
       _ ≤ K^2*(Ce/Real.log y^2) := by
            rw [←Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (ee y hY.2.1 ρ hρ hρl) (sq_nonneg _)
       _ = _ := by ring

end FortyBoxGram
end
