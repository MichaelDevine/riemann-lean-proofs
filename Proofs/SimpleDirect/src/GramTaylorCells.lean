/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramCellTerms
open MeasureTheory Filter Set Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open Native

def termOf {d : ℕ} (i j : ℕ) (θ : ℝ) (k : ℂ) (P : Fin d → ℕ → ℂ) (L R : ℕ → ℂ)
    (t : Fin 4 → ℕ) (q : Fin d → ℕ) : CellTerm d where
  mass := coeffExp k (t 0)*(∏ a,P a (q a))*L (t 2)*R (t 3)*
    (endpointCoef (i+1) (i+t 2) θ:ℂ)*(endpointCoef (j+1) (j+t 3) θ:ℂ)
  powers := q
  lpow := i+t 2
  rpow := j+t 3

def cellTerms {d : ℕ} (i j n : ℕ) (θ : ℝ) (k : ℂ) (P : Fin d → ℕ → ℂ) (L R : ℕ → ℂ) :=
  (assignments 4 n).flatMap fun t => (assignments d (t 1)).map (termOf i j θ k P L R t)

private theorem product_jets {d : ℕ} {τ : ℝ} (hτ : 0<τ) (n : ℕ) (K : Fin d → ℂ → ℂ)
    (P : Fin d → ℕ → ℂ) (x : Fin d → ℝ) (hK : ∀ i,ContDiff ℂ ⊤ (K i))
    (hk : ∀ i m,cc τ m (K i)=P i m*(x i:ℂ)^m) :
    cc τ n (fun z => ∏ i,K i z)=((assignments d n).map fun q =>
      (∏ i,P i (q i))*((∏ i,(x i)^(q i):ℝ):ℂ)).sum := by
  rw [cc_all_factors d n hτ K hK]
  apply congrArg List.sum; apply List.map_congr_left; intro q _
  simp only [hk,Finset.prod_mul_distrib,Complex.ofReal_prod,Complex.ofReal_pow]

theorem taylor_cell {d : ℕ} {τ : ℝ} (hτ : 0<τ) (n i j : ℕ) (θ : ℝ) (k : ℂ) (x : Fin d → ℝ)
    (U V : ℝ) (A B : ℂ → ℂ) (K : Fin d → ℂ → ℂ)
    (P : Fin d → ℕ → ℂ) (L R : ℕ → ℂ)
    (hA : ContDiff ℂ ⊤ A) (hB : ContDiff ℂ ⊤ B) (hK : ∀ a, ContDiff ℂ ⊤ (K a))
    (ha : ∀ m,cc τ m A=L m*(endpointCoef (i+1) (i+m) θ:ℂ)*(U:ℂ)^(i+m))
    (hb : ∀ m,cc τ m B=R m*(endpointCoef (j+1) (j+m) θ:ℂ)*(V:ℂ)^(j+m))
    (hk : ∀ a m,cc τ m (K a)=P a m*(x a:ℂ)^m) :
    cc τ n (fun z => exp (k*z)*(∏ a,K a z)*A z*B z)=
      ((cellTerms i j n θ k P L R).map fun a => a.point x U V).sum := by
  let f : Fin 4 → ℂ → ℂ := ![fun z => exp (k*z),fun z => ∏ a,K a z,A,B]
  have hF (a : Fin 4) : ContDiff ℂ ⊤ (f a) := by
    fin_cases a
    · change ContDiff ℂ ⊤ (fun z : ℂ => exp (k*z)); fun_prop
    · change ContDiff ℂ ⊤ (fun z => ∏ a,K a z)
      exact contDiff_prod fun a _ => hK a
    · exact hA
    · exact hB
  have hsplit (z : ℂ) : exp (k*z)*(∏ a,K a z)*A z*B z=∏ a,f a z := by
    rw [Fin.prod_univ_four]; rfl
  simp only [hsplit,cc_all_factors 4 n hτ f hF,cellTerms,List.map_flatMap,sum_frags]
  apply congrArg List.sum; apply List.map_congr_left; intro t _
  rw [Fin.prod_univ_four]
  change cc τ (t 0) (fun z => exp (k*z))*cc τ (t 1) (fun z => ∏ a,K a z)*cc τ (t 2) A*cc τ (t 3) B = _
  rw [cc_exp hτ,product_jets hτ (t 1) K P x hK hk,ha,hb]
  let J := fun q : Fin d → ℕ => (∏ a,P a (q a))*((∏ a,(x a)^(q a):ℝ):ℂ)
  let D := coeffExp k (t 0)*(L (t 2)*(endpointCoef (i+1) (i+t 2) θ:ℂ)*(U:ℂ)^(i+t 2))*
    (R (t 3)*(endpointCoef (j+1) (j+t 3) θ:ℂ)*(V:ℂ)^(j+t 3))
  have re : k^(t 0)/((t 0).factorial :ℂ)*((assignments d (t 1)).map J).sum*
      (L (t 2)*(endpointCoef (i+1) (i+t 2) θ:ℂ)*(U:ℂ)^(i+t 2))*
      (R (t 3)*(endpointCoef (j+1) (j+t 3) θ:ℂ)*(V:ℂ)^(j+t 3))=D*((assignments d (t 1)).map J).sum := by
    dsimp only [D,coeffExp]; ring
  rw [re,mul_frags]
  simp only [List.map_map]
  apply congrArg List.sum; apply List.map_congr_left; intro q _
  dsimp only [D,J,Function.comp_apply,termOf,CellTerm.point]
  ring
end FortyBoxGram.Physical
end
