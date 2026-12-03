/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramSiteSeries
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Series
open Physical

def symbols (p : FortyBoxGram.Sum) : Laurent := (p.map fun w => mono (key w) w.coeff).sum

theorem price_symbols (p : FortyBoxGram.Sum) (m j : ℕ) (θ : ℚ) : priced m j θ (symbols p)=(p.map (evalTerm m j θ)).sum := by
  induction p with
  | nil => simp [symbols]
  | cons a p ih =>
    have hs : symbols (a::p)=mono (key a) a.coeff+symbols p := by simp [symbols]
    simp only [hs,map_add,priced_term,ih,List.map_cons,List.sum_cons]

theorem series_four (n : ℕ) (A B C D : Taylor) : PowerSeries.coeff n (A*B*C*D)=
    ((assignments 4 n).map fun t => PowerSeries.coeff (t 0) A*PowerSeries.coeff (t 1) B*
      PowerSeries.coeff (t 2) C*PowerSeries.coeff (t 3) D).sum := by
  let f : Fin 4 → Taylor := ![A,B,C,D]
  have h : A*B*C*D=∏ i,f i := by rw [Fin.prod_univ_four]; rfl
  rw [h,series_allocations]; apply congrArg List.sum
  apply List.map_congr_left; intro t _
  rw [Fin.prod_univ_four]; rfl

theorem symbols_cellRats {d : ℕ} (S T : Finset (Fin d)) (b : Fin d → ℕ) (k : ℚ) (P : Fin d → ℕ → ℚ)
    (L R : ℕ → ℚ) (n : ℕ) : symbols (cellRats S T b k P L R n)= PowerSeries.coeff n (factorSeries S T b k P L R) := by
  simp only [symbols,cellRats,List.map_flatMap,sum_parts,factorSeries,PowerSeries.coeff_C_mul,series_four,mul_parts]
  apply congrArg List.sum; apply List.map_congr_left; intro t _
  rw [series_allocations d (t 1) (siteSeries S T b P)]
  let D := diagonal*PowerSeries.coeff (t 0) (exponential k)*PowerSeries.coeff (t 2) (leftJet L)*PowerSeries.coeff (t 3) (rightJet R)
  let J := fun (q : Fin d → ℕ) => ∏ a,PowerSeries.coeff (q a) (siteSeries S T b P a)
  have he : diagonal*(PowerSeries.coeff (t 0) (exponential k)*((assignments d (t 1)).map J).sum*
      PowerSeries.coeff (t 2) (leftJet L)*PowerSeries.coeff (t 3) (rightJet R)) =
      D*((assignments d (t 1)).map J).sum := by dsimp only [D]; ring
  rw [he,mul_parts]
  simp only [List.map_map]
  apply congrArg List.sum; apply List.map_congr_left; intro q _
  change mono (key (nativeTerm S T b k P L R t q)) (nativeTerm S T b k P L R t q).coeff=D*J q
  rw [atom_separated]; dsimp only [D,J]; ring

theorem evalRays_series (l r : FortyBoxMarked.Label) (i j n : ℕ) (θ k : ℚ) (P : PrimeRole → ℕ → ℚ) (L R : ℕ → ℚ) :
    evalRays l r i j n θ k P L R = priced (i+1) (j+1) θ (PowerSeries.coeff n
      (∑ t : LabelPattern l r,∑ E : Finset (Fin (Pattern.Dim t)),factorSeries (E∪Pattern.leftSet t)
        (E∪Pattern.rightSet t) (labelDegree l r t) k (fun a => P (slotRole E (Pattern.leftSet t) (Pattern.rightSet t) a)) L R)) := by
  simp only [evalRays,map_sum,←symbols_cellRats,price_symbols]
end FortyBoxGram.Series
end
