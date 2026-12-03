/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramSeriesAllocations
open scoped BigOperators Nat
noncomputable section
namespace FortyBoxGram.Series
open Physical Native

def siteKey {d : ℕ} (S T : Finset (Fin d)) (i : Fin d) (w : ℕ) : Exponents :=
  let v : ℤ := -((w+1:ℕ):ℤ)
  if i∈S then (if i∈T then (0,0,v) else (v,0,0)) else (0,v,0)

theorem signed_axisDegree {d : ℕ} (p : Fin d → ℕ) :
    (∑ i,-((p i+1:ℕ):ℤ))=-(axisDegree p:ℤ) := by
  simp [axisDegree,Finset.sum_add_distrib]

theorem siteKey_sum {d : ℕ} (S T : Finset (Fin d)) (p : Fin d → ℕ) :
    let l := fun i => p ((leftNumber S T i).1.1)
    let r := fun i => p ((rightNumber S i).1)
    let h := fun i => p ((commonNumber S T i).1.1)
    (∑ i,siteKey S T i (p i))=(-(axisDegree l:ℤ),-(axisDegree r:ℤ),-(axisDegree h:ℤ)) := by
  dsimp only
  let per := budgetPerm S T
  obtain ⟨a,b,c⟩ := budgetPerm_sites S T
  have H (i) : siteKey S T (atShared per i) (p (atShared per i))=(0,0,-((p ((commonNumber S T i).1.1)+1:ℕ):ℤ)) := by
    dsimp only [per]; rw [a]; simp [siteKey,(commonNumber S T i).1.2,(commonNumber S T i).2]
  have L (i) : siteKey S T (atLeft per i) (p (atLeft per i))=(-((p ((leftNumber S T i).1.1)+1:ℕ):ℤ),0,0) := by
    dsimp only [per]; rw [b]; simp [siteKey,(leftNumber S T i).1.2,(leftNumber S T i).2]
  have R (i) : siteKey S T (atRight per i) (p (atRight per i))=(0,-((p ((rightNumber S i).1)+1:ℕ):ℤ),0) := by
    dsimp only [per]; rw [c]; simp [siteKey,(rightNumber S i).2]
  let F := fun i => siteKey S T i (p i)
  have split : (∑ i,F i)=(∑ i,F (atShared per i))+(∑ i,F (atLeft per i))+(∑ i,F (atRight per i)) := by
    rw [←per.sum_comp F,Fin.sum_univ_add,Fin.sum_univ_add]; simp only [atShared,atLeft,atRight,add_assoc]
  dsimp only [F] at split
  rw [split]
  simp only [H,L,R]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,Finset.sum_const_zero,zero_add,add_zero,signed_axisDegree]

def siteSeries {d : ℕ} (S T : Finset (Fin d)) (b : Fin d → ℕ) (P : Fin d → ℕ → ℚ) (i : Fin d) : Taylor :=
  PowerSeries.mk fun n => mono (siteKey S T i (b i+1+n)) (P i n*((b i+1+n).factorial:ℚ))

def leftJet (L : ℕ → ℚ) : Taylor := PowerSeries.mk (fun n => mono (1-(n:ℤ),0,0) (L n))
def rightJet (R : ℕ → ℚ) : Taylor := PowerSeries.mk (fun n => mono (0,1-(n:ℤ),0) (R n))
def diagonal := mono (0,0,-1) 1

def factorSeries {d : ℕ} (S T : Finset (Fin d)) (b : Fin d → ℕ) (k : ℚ) (P : Fin d → ℕ → ℚ) (L R : ℕ → ℚ) : Taylor :=
  PowerSeries.C diagonal*(exponential k*(∏ a,siteSeries S T b P a)*leftJet L*rightJet R)

theorem atom_separated {d : ℕ} (S T : Finset (Fin d)) (b : Fin d → ℕ) (k : ℚ) (P : Fin d → ℕ → ℚ)
    (L R : ℕ → ℚ) (t : Fin 4 → ℕ) (q : Fin d → ℕ) :
    let X := nativeTerm S T b k P L R t q
    mono (key X) X.coeff =
      diagonal*(PowerSeries.coeff (t 0) (exponential k)*(∏ a,PowerSeries.coeff (q a) (siteSeries S T b P a))*
        PowerSeries.coeff (t 2) (leftJet L)*PowerSeries.coeff (t 3) (rightJet R)) := by
  let p := fun a => b a+1+q a
  simp only [exponential,siteSeries,leftJet,rightJet,PowerSeries.coeff_mk,separated_monos,diagonal,mono_mul,zero_add]
  rw [siteKey_sum S T p]
  simp only [key,nativeTerm,qExp,Finset.prod_mul_distrib]
  congr 1
  · ext <;> dsimp [p] <;> push_cast <;> ring
  · try dsimp only [p]
    ring
end FortyBoxGram.Series
end
