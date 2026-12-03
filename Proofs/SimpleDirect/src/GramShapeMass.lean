/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramNativeShapeSum

open scoped BigOperators Nat Real
open Distinct67 BHB.MTP
open Classical
noncomputable section
namespace FortyBoxGram.Physical

theorem mark_tuple_mass {d : ℕ} :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X L : ℝ}, 1 ≤ X → 1 ≤ L → Real.log X ≤ L → ∀ r : Fin d → ℕ,
    (∑ p ∈ distinctPrimeTuples d X, ∏ i, (Real.log (p i)/L)^(r i+2)/(p i:ℝ)) ≤ K := by
  obtain ⟨C,hC,h⟩ := prime_mark_mass
  refine ⟨(1+C)^d,by positivity,?_⟩
  intro X L hX hL hXL r
  have hl : 0 < L := by linarith
  let S := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  let w := fun (i : Fin d) (q : ℕ) => (Real.log q/L)^(r i+2)/(q:ℝ)
  have hw (i : Fin d) (q : ℕ) : 0 ≤ w i q := div_nonneg
    (pow_nonneg (div_nonneg (Real.log_natCast_nonneg q) hl.le) _) (Nat.cast_nonneg _)
  have hmass (i : Fin d) : ∑ q ∈ S, w i q ≤ 1+C := by
    refine (h hX hl hXL (r i+1)).trans ((div_le_iff₀ hl).mpr ?_)
    calc _ ≤ L+C*L := add_le_add hXL (le_mul_of_one_le_right hC hL)
         _ = _ := by ring
  have pooled : (∑ a ∈ distinctPrimeTuples d X, ∏ k, w k (a k)) ≤
      ∏ k, ∑ q ∈ S, w k q := by
    rw [Finset.prod_univ_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ => Finset.prod_nonneg fun k _ => hw k (a k))
  refine pooled.trans ?_
  simpa using Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun q _ => hw i q)
    (fun i (_ : i ∈ Finset.univ) => hmass i)

theorem relative_mass (d : ℕ) (r : Fin d → ℕ) (T : ℝ) (p : Fin d → ℕ) :
    rawMon r T p * (∏ i, (1:ℝ)/(p i:ℝ)) = markedMass r T p := by
  simp only [rawMon,markedMass,←Finset.prod_mul_distrib,mul_one_div]

theorem summed_factor_bound {d : ℕ} (p : Fin d ↪ ℕ) (hp : ∀ i, (p i).Prime)
    (A B : Finset (Fin d)) (hAB : A ∪ B=Finset.univ) (e α ν β w : ℂ) {K : ℝ}
    (hK : 0 ≤ K) (hu : ∀ i k, ‖arithmeticFactor e α ν β w k (p i)‖ ≤ K) :
    let P := ∏ i ∈ A, p i
    let Q := ∏ i ∈ B, p i
    (∑ D ∈ (P.primeFactors ∪ Q.primeFactors).powerset, ‖patternFactor P Q D e α ν β w‖) ≤
      ((2:ℝ)^d*K^d)*(∏ i, 1/(p i:ℝ)) := by
  dsimp only
  rw [primeFactors_coordinates p hp A,primeFactors_coordinates p hp B,←Finset.map_union,hAB,sum_prime_masks p]
  calc _ ≤ ∑ _E : Finset (Fin d), K^d*(∏ i, 1/(p i:ℝ)) := by
             refine Finset.sum_le_sum fun E _ => ?_
             rw [patternFactor_coords p hp E A B hAB,norm_prod]
             have hm (i : Fin d) : ‖arithmeticFactor e α ν β w (slotRole E A B i) (p i)/(p i:ℂ)‖ ≤
                 K*(1/(p i:ℝ)) := by
               rw [norm_div,Complex.norm_natCast,mul_one_div]
               exact div_le_div_of_nonneg_right (hu i _) (Nat.cast_nonneg _)
             have bound := Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i (_ : i ∈ Finset.univ) => hm i)
             simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using bound
       _ = _ := by simp; ring

end FortyBoxGram.Physical
end
