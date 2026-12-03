/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramResidualFactor
import GramShapeMertens

open MeasureTheory Complex BHB.MTP Distinct67
open scoped BigOperators
open Classical
noncomputable section
namespace FortyBoxGram.Physical

theorem patternFactor_coords {I : Type*} [Fintype I] [DecidableEq I] (x : I ↪ ℕ) (hx : ∀ i, (x i).Prime)
    (E A B : Finset I) (hAB : A ∪ B = Finset.univ) (e α ν β w : ℂ) :
    patternFactor (∏ i ∈ A, x i) (∏ i ∈ B, x i) (E.map x) e α ν β w =
    ∏ i, arithmeticFactor e α ν β w (slotRole E A B i) (x i)/(x i:ℂ) := by
  unfold patternFactor
  rw [primeFactors_coordinates x hx A,primeFactors_coordinates x hx B,←Finset.map_union,hAB,Finset.prod_map]
  simp only [Function.comp_apply,primeRole_coordinates,arithmeticFactor]

/-- The whole averaged term at any joint tuple of distinct prime
coordinates, with the masks now on its index set. The common placement
is a union on *both* sides, so even an unpaired common mark shortens
both remaining polynomials. -/
theorem averagedTerm_coords {d : ℕ} (T θ : ℝ) (hT : 1 < T) (p : Fin d ↪ ℕ)
    (hp : ∀ i, (p i).Prime) (A B : Finset (Fin d)) (hAB : A ∪ B=Finset.univ)
    (i j : ℕ) (e α ν β w : ℂ) :
    let L := Real.log T
    let x := fun k => un T (p k)
    let a := Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap i) θ (e+w)
    let q := Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ e α ν β w
    (L:ℂ)*averagedTerm i j (T^θ) (e/L) (α/L) (ν/L) (β/L) (w/L) (∏ k ∈ A, p k) (∏ k ∈ B, p k) =
      (monoNorm i*monoNorm j:ℂ)*∑ E : Finset (Fin d),
      (∏ k, arithmeticFactor (e/L) (α/L) (ν/L) (β/L) (w/L) (slotRole E A B k) (p k)/(p k:ℂ))*
        residualAmplitude θ (E ∪ A) (E ∪ B) a q x := by
  let L := Real.log T
  have hL : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hT).ne'
  dsimp only [averagedTerm]
  have he := primeFactors_coordinates p hp
  rw [he A,he B,←Finset.map_union,hAB,sum_prime_masks p]
  rw [mul_left_comm,Finset.mul_sum]
  refine congrArg (fun v : ℂ => (monoNorm i*monoNorm j:ℂ)*v) (Finset.sum_congr rfl (fun E _ => ?_))
  rw [patternFactor_coords p hp E A B hAB]
  have left := cutoff_coordinates p hp E A
  have right := cutoff_coordinates p hp E B
  have hla := (congrArg (endpoint (T^θ)) left).trans (endpoint_coord T θ hT p hp _)
  have hlq := (congrArg (endpoint (T^θ)) right).trans (endpoint_coord T θ hT p hp _)
  rw [endpoint_integral_scale T θ hT _ _ _ _ _ hla hlq]
  unfold residualAmplitude
  change (L:ℂ)*(_*(_/(L:ℂ))) = _*_
  field_simp [hL]

end FortyBoxGram.Physical
end
