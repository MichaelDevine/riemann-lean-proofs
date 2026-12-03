/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramNativeSeries
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Series
open Physical

def priced (m j : ℕ) (θ : ℚ) : Laurent →+ ℚ :=
  ((Finsupp.linearCombination ℚ (fun e : Exponents => evalTerm m j θ ⟨1,0,e.1,e.2.1,e.2.2⟩)).toAddMonoidHom).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem priced_mono (m j : ℕ) (θ : ℚ) (e : Exponents) (v : ℚ) :
    priced m j θ (mono e v)=evalTerm m j θ ⟨v,0,e.1,e.2.1,e.2.2⟩ := by
  change Finsupp.linearCombination ℚ (fun y : Exponents => evalTerm m j θ ⟨1,0,y.1,y.2.1,y.2.2⟩) ((AddMonoidAlgebra.single e v).coeff)=_
  rw [AddMonoidAlgebra.coeff_single,Finsupp.linearCombination_single,smul_eq_mul]
  simp only [evalTerm]; split_ifs <;> ring

theorem priced_term (m j : ℕ) (θ : ℚ) (t : Term) : priced m j θ (mono (key t) t.coeff) = evalTerm m j θ t := by
  rw [priced_mono]; rfl

theorem price_zero (p : FortyBoxGram.Sum) (hp : ∀ t∈p,t.degree=0) (m j : ℕ) (θ : ℚ) :
    priced m j θ (PowerSeries.coeff 0 (series p))=(p.map (evalTerm m j θ)).sum := by
  induction p with
  | nil => simp [series]
  | cons a p ih =>
    have ha := hp a (by simp)
    have hi := ih (fun t h => hp t (by simp [h]))
    have he : series (a::p)=term a+series p := by simp [series]
    simp only [he,map_add,List.map_cons,List.sum_cons,hi]
    rw [term,PowerSeries.coeff_monomial,ha,if_pos rfl,priced_term]

def exponential (k : ℚ) : Taylor := PowerSeries.mk (fun n => mono 0 (qExp k n))

theorem mono_series_coefficient (e : Exponents) (v : ℚ) (d : ℕ) (F : Taylor) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.monomial d (mono e v))*F)=
      if d≤n then mono e v*PowerSeries.coeff (n-d) F else 0 := by
  rw [coeff_mul]
  simp only [PowerSeries.coeff_monomial,ite_mul,zero_mul, Finset.sum_ite_eq',Finset.mem_range,Nat.lt_succ_iff]

theorem exp_coeff (k : ℤ) (n : ℕ) (p : FortyBoxGram.Sum) :
    series (expCoeff k n p)=PowerSeries.C (PowerSeries.coeff n (series p*exponential k)) := by
  induction p with
  | nil => simp [expCoeff,series]
  | cons t p ih =>
    have hs : series (t::p)=term t+series p := by simp [series]
    rw [hs,add_mul,map_add,map_add,←ih]
    have hcoef : PowerSeries.coeff n (term t*exponential k)=
        if t.degree≤n then mono (key t) (t.coeff*(k:ℚ)^(n-t.degree)/((n-t.degree) ! :ℚ)) else 0 := by
      rw [term,mono_series_coefficient]
      by_cases ht : t.degree≤n
      · simp only [ht,if_true,exponential,PowerSeries.coeff_mk,mono_mul,add_zero,qExp]
        congr 1; ring
      · simp [ht]
    rw [hcoef]
    by_cases ht : t.degree≤n
    · simp [ht,expCoeff,series,term,key,PowerSeries.monomial_zero_eq_C]
    · simp [ht,expCoeff,series]
end FortyBoxGram.Series
end
