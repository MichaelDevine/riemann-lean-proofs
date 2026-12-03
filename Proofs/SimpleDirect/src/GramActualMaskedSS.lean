/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramJointFinite
import GramActualSSReplacement

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open BHB.MTP
noncomputable section
open Classical
namespace FortyBoxGram
open FortyBoxMarked Native

def maskedTerm (i j : ℕ) (y : ℝ) (e α ν β w : ℂ) (P Q : ℕ) : ℂ :=
  let N := ⌊y⌋₊
  let a := fun p : ℕ => (p:ℂ)^(-(e+w))
  let q := taup e α ν β w
  let A := fun n : ℕ => leftLogProfile i y (e+w) (Real.log (y/n))
  let B := fun n : ℕ => rightLogProfile j y e α ν β w (Real.log (y/n))
  let S := P.primeFactors ∪ Q.primeFactors
  ∑ D ∈ S.powerset, commonWeight e α ν β (carrier D)*
      ∑ m ∈ Finset.Icc 1 (N/carrier D), if avoids S m then commonWeight e α ν β m*
        maskedPayload N P Q a q A B D (carrier D*m) else 0

def maskedSS (l r : Label) (i j : ℕ) (y L : ℝ) (e α ν β w : ℂ) : ℂ :=
  jointValue l r ⌊y⌋₊ L (maskedTerm i j y e α ν β w)

/-- Finite exact evaluation of the entire diagonal formed from the two
marked comparison profiles at independent physical monomials. -/
theorem diagonal_eq_masked (l r : Label) (i j : ℕ) (y L : ℝ) (hy : 0 ≤ y)
    (e α ν β w : ℂ) :
    (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n:ℂ)^2*psiN e α ν β n*
      (markProfile l y L (phaseCoeff (aWeight (e+w))) (baseA i y (e+w)) n*
       markProfile r y L (phaseCoeff (qWeight (taup e α ν β w))) (baseQ j y e α ν β w) n)) =
      maskedSS l r i j y L e α ν β w := by
  let N := ⌊y⌋₊
  let S := Finset.Icc 1 N
  let a := fun p : ℕ => (p:ℂ)^(-(e+w))
  let q := taup e α ν β w
  let A := baseA i y (e+w)
  let B := baseQ j y e α ν β w
  let f := fun n P Q => peeledValue N n (aWeight (e+w)) A P*peeledValue N n (qWeight q) B Q
  let c := fun n : ℕ => (μ n:ℂ)^2*psiN e α ν β n
  calc _ = ∑ n ∈ S, c n*jointValue l r N L (f n) := by
             refine Finset.sum_congr rfl fun n hn => congrArg (c n * ·) ?_
             obtain ⟨hn1,hnN⟩ := Finset.mem_Icc.mp hn
             apply profile_pair_formula l r y L _ _ A B (by simp [aWeight]) (by simp [qWeight])
               (aWeight_mul _) (qWeight_mul _) n hn1 ((Nat.le_floor_iff hy).mp hnN)
       _ = jointValue l r N L (fun P Q => ∑ n ∈ S, c n*f n P Q) := jointValue_sum l r N L S c f
       _ = _ := by
             change jointValue l r N L _ = jointValue l r N L (maskedTerm i j y e α ν β w)
             refine jointValue_congr l r N L (fun P Q => ∑ n ∈ S, c n*f n P Q)
               (maskedTerm i j y e α ν β w) fun P Q hP hQ => ?_
             dsimp only [f,c,S,N,A,B,maskedTerm]
             simp_rw [peeled_aWeight (e+w) _ _ _ _ hP,baseA_log,baseQ_log]
             exact fixed_tuple_outer ⌊y⌋₊ P Q hP hQ e α ν β a q _ _

/-- RH, with no marked arithmetic hypothesis: the physical shifted Gram
SS differs from its explicit sum over matching, mask, and residual
modulus by O(log(y)^(-2)), uniformly on the five-shift closed collar. -/
theorem actual_SS_masked (hRH : RiemannHypothesis) (i j : ℕ) :
    ∃ C Y : ℝ, 0 ≤ C ∧ ∀ {θ T ρ : ℝ}, 0 < θ → θ ≤ 1 → 1 < T → Y ≤ BHB.ymol θ T →
      1 ≤ Real.log (BHB.ymol θ T) → 0 < ρ → ρ*Real.log (BHB.ymol θ T) ≤ 1/100 →
      ∀ (e α ν β w : ℂ), ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
      ∀ l r : Label, let y := BHB.ymol θ T
      ‖crossSS (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ) y e α ν β w -
        maskedSS l r i j y (Real.log T) e α ν β w‖ ≤ C/Real.log y^2 := by
  obtain ⟨C,Y,hC,h⟩ := actual_SS_replacement hRH i j
  refine ⟨C,Y,hC,?_⟩
  intro θ T ρ hθ ht hT hy hl hρ hρl e α ν β w he hα hν hβ hw l r
  have hy0 : 0 ≤ BHB.ymol θ T := Real.rpow_nonneg (by linarith : 0 ≤ T) _
  dsimp only
  rw [←diagonal_eq_masked l r i j _ _ hy0]
  exact h hθ ht hT hy hl hρ hρl e α ν β w he hα hν hβ hw l r

end FortyBoxGram
end
