/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Explicit 0-, 1-, and 2-free-prime integrals for an actual marked mean. -/
import MixedPhysicalUnit
import ReflectedOrthant

noncomputable section
open MeasureTheory Polynomial Distinct67 Distinct67.WPD.MMAux
open scoped BigOperators
namespace FortyBoxMarked.Mixed

def markZero : Label → ℝ
  | .empty => 1
  | .one _ | .two _ _ => 0

def markOne : Label → ℝ → ℝ
  | .empty,_ => 1
  | .one a,x => x^(a+1)
  | .two _ _,_ => 0

def markTwo : Label → ℝ → ℝ → ℝ
  | .empty,_,_ => 1
  | .one a,x,y => x^(a+1)+y^(a+1)
  | .two a b,x,y => x^(a+1)*y^(b+1)+x^(b+1)*y^(a+1)

private theorem emptySubsets : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
  ext a; simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]; exact Subsingleton.elim _ _

def freeIntegral (l : Label) (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) : ℝ :=
  ∫ x in Set.Ici (0:Fin (0+r) → ℝ), weightedGr l P θ (d:=0) (fun _ => 1) r x

theorem free_zero (l : Label) (P : Polynomial ℝ) (θ : ℝ) :
    freeIntegral l P θ 0 = Pc P θ 0 / 2 * markZero l := by
  have hset : Set.Ici (0:Fin 0 → ℝ) = Set.univ := by ext x; simp [Set.mem_Ici]
  unfold freeIntegral
  change (∫ x in Set.Ici (0:Fin 0 → ℝ), weightedGr l P θ (d:=0) (fun _ => 1) 0 x)=_
  rw [hset,setIntegral_univ,integral_fin0]
  simp only [weightedGr,weightedHr,emptySubsets,
    Finset.sum_singleton,Finset.card_empty,pow_zero,Finset.sum_empty,Finset.univ_eq_empty,Finset.prod_empty,
    one_mul,Finset.compl_empty,psi,zero_add,sub_zero,one_pow]
  cases l <;> simp [markAt,powerSum,markZero] <;> ring

theorem free_one (l : Label) {P : Polynomial ℝ} (hp : P.eval 0=0) {θ : ℝ} (hθ : 0<θ) :
    freeIntegral l P θ 1 = ∫ t in 0..θ, Pc P θ t*(1-t/2)*markOne l t := by
  unfold freeIntegral
  rw [← integral_indicator measurableSet_Ici, integral_fin1]
  rw [← integral_ind_mul hθ.le (fun t ht => by rw [Pc_eq_zero hp hθ ht.le,zero_mul,zero_mul])]
  congr 1
  funext t
  by_cases h : 0≤t
  · rw [Set.indicator_of_mem (show (fun _ : Fin 1 => t) ∈ Set.Ici 0 from fun _=>h)]
    simp only [weightedGr,weightedHr,emptySubsets,Finset.sum_singleton,Finset.card_empty,Finset.compl_empty,Finset.sum_empty,Finset.univ_eq_empty]
    cases l <;> simp [markOne,markAt,powerSum,psi,
      Fin.sum_univ_one,ind_of_nonneg h,pow_add] <;> ring
  · rw [Set.indicator_of_notMem (fun k : (fun _ : Fin 1 => t) ∈ Set.Ici 0 => h (k 0)),
      ind_of_neg (lt_of_not_ge h),zero_mul]

theorem free_two (l : Label) (P : Polynomial ℝ) (θ : ℝ) :
    freeIntegral l P θ 2 = ∫ z : ℝ×ℝ, ind z.1 * ind z.2 * (Pc P θ (z.1+z.2) * markTwo l z.1 z.2) := by
  unfold freeIntegral
  rw [← integral_indicator measurableSet_Ici,integral_fin2]
  congr 1
  funext z
  rcases z with ⟨x,y⟩
  let v : Fin 2 → ℝ := Fin.cons x (Fin.cons (α:=fun _ : Fin 1 => ℝ) y finZeroElim)
  have inS : v ∈ Set.Ici 0 ↔ 0≤x ∧ 0≤y := by
    constructor
    · intro k; exact ⟨k 0,k 1⟩
    · intro k i
      fin_cases i <;> first | exact k.1 | exact k.2
  by_cases h : 0≤x ∧ 0≤y
  · rw [Set.indicator_of_mem (inS.mpr h)]
    simp only [weightedGr,weightedHr,emptySubsets,Finset.sum_singleton,Finset.card_empty,Finset.compl_empty,Finset.sum_empty,Finset.univ_eq_empty]
    cases l <;> simp [v,markAt,powerSum,psi,markTwo,
      Fin.prod_univ_two,Fin.sum_univ_two,ind_of_nonneg h.1,ind_of_nonneg h.2,pow_add] <;> ring_nf <;> simp
  · rw [Set.indicator_of_notMem (fun k=>h (inS.mp k))]
    rcases not_and_or.mp h with h|h
    · simp [ind_of_neg (lt_of_not_ge h)]
    · simp [ind_of_neg (lt_of_not_ge h)]

theorem physicalMeanSlices (rh : RiemannHypothesis) (w : BHB.Weight) (l : Label)
    (P : Polynomial ℝ) (hp : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (ht : θ < 1/2) :
    MomentLimit w.toHeightWeight (fun T z => (physicalDetector l P θ T z).re)
      (Pc P θ 0/2*markZero l + (∫ t in 0..θ, Pc P θ t*(1-t/2)*markOne l t) +
       (1/2)*(∫ z : ℝ×ℝ, ind z.1 * ind z.2 * (Pc P θ (z.1+z.2) * markTwo l z.1 z.2))) := by
  have H := physicalUnit rh w l P hp hθ ht
  change MomentLimit _ _ (∑ r ∈ Finset.range 3, (r.factorial:ℝ)⁻¹ * freeIntegral l P θ r) at H
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,inv_one,one_mul,free_zero,free_one l hp hθ,free_two] at H
  convert H using 2 <;> norm_num [Nat.factorial]

#print axioms physicalMeanSlices
end FortyBoxMarked.Mixed
end
