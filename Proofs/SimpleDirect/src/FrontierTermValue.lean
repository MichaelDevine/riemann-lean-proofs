/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Pointwise interpretation and orientation of each emitted physical word pair. -/
import FrontierTerms
import FrontierLocWords
import FrontierLocalizerEntries
noncomputable section
open Distinct67 FrontierCausalTents FrontierLocalizerEntries
open scoped BigOperators
namespace Frontier318
def sample (L : ℕ→ℂ) (x : Pair) := value L x.1*star (value L x.2)
def weighted (L : ℕ→ℂ) (t : Term) := (t.1:ℂ)*sample L t.2
def interpret (L : ℕ→ℂ) (ts : List Term) := (ts.map (weighted L)).sum
theorem sample_mul (L : ℕ→ℂ) (p q : Pair) :
    sample L (plusPair p q)=sample L p*sample L q := by simp [sample,value,plusPair]; ring
theorem sample_swap (L : ℕ→ℂ) (p : Pair) : sample L (swap p)=star (sample L p) := by
  simp [sample,swap]; ring
theorem interpret_swap (L : ℕ→ℂ) (ts : List Term) :
    interpret L (ts.map (fun t=>(t.1,swap t.2)))=star (interpret L ts) := by
  induction ts with
  | nil => simp [interpret]
  | cons a ts ih =>
    simp only [interpret,List.map_cons,List.sum_cons,map_add] at ih ⊢
    rw [ih]
    simp [weighted,sample_swap,mul_comm]

def J (ψ T : ℝ) (z : ℂ) (a b : ℕ) := if b ≤ a then
  (10:ℂ)*(down ψ T z (a-b)+(if a-b=0 then 0 else up ψ T z (a-b-1))) else 0

theorem directed_value (ψ T : ℝ) (z : ℂ) (a b : ℕ) :
    interpret (field ψ T z) (directed a b) = -J ψ T z a b := by
  by_cases h : b ≤ a
  · by_cases e : a-b=0 <;>
      simp [interpret,directed,J,h,e,taps,weighted,sample,value,field,down,up] <;> push_cast <;> ring
  · simp [interpret,directed,J,h]

def entry (ψ T : ℝ) (z : ℂ) (m : ℕ) (a b : ℕ) :=
  (if a=b then (10:ℂ)/ψ else 0)-J ψ T z a b-star (J ψ T z b a)-m

theorem physical_entry {ψ T : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (hT : 1 < T)
    (z : ℂ) (m : ℕ) (i j : Fin 10) :
    100*(Mo FrontierBoxKernel.win ψ T z-(m:ℂ) • ccStar FrontierBoxKernel.win) i j =
      entry ψ T z m i.val j.val := by
  change 100*(Gmat FrontierBoxKernel.win ψ i j-Jwin FrontierBoxKernel.win ψ T i j z-
    star (Jwin FrontierBoxKernel.win ψ T j i z)-(m:ℂ)*ccStar FrontierBoxKernel.win i j)=_
  have ha := gram ψ i j
  have hb := prime_entry i j hψ hψ1 hT z
  have hc := congrArg (star : ℂ → ℂ) (prime_entry j i hψ hψ1 hT z)
  change 100*Jwin FrontierBoxKernel.win ψ T i j z=J ψ T z i.val j.val at hb
  change star (100*Jwin FrontierBoxKernel.win ψ T j i z)=star (J ψ T z j.val i.val) at hc
  simp only [star_mul',star_ofNat] at hc
  have hd := centering i j
  unfold entry
  simp only [Fin.val_eq_val]
  linear_combination ha - hb - hc - (m:ℂ)*hd

theorem kernel_value (T : ℝ) (z : ℂ) (m a b : ℕ) :
    interpret (field FrontierWords.psi T z) (kernelTerms m a b) =
      entry FrontierWords.psi T z m a b := by
  let L:=field FrontierWords.psi T z
  have h (x y:List Term) : interpret L (x++y)=interpret L x+interpret L y := by simp [interpret]
  change interpret L _=_
  rw [kernelTerms,h,h,interpret_swap]
  change _+interpret (field FrontierWords.psi T z) _+star (interpret (field FrontierWords.psi T z) _)=_
  rw [directed_value,directed_value]
  unfold entry
  by_cases he:a=b <;> simp [interpret,weighted,sample,value,he] <;> push_cast <;> ring

theorem lf_value (T : ℝ) (z : ℂ) (m : ℕ) (a b : Column) :
    interpret (field FrontierWords.psi T z) (lfTerms m a b) =
      entry FrontierWords.psi T z m a.bin b.bin *
      (sample (field FrontierWords.psi T z) (normal a) * star (sample (field FrontierWords.psi T z) (normal b))) := by
  let L:=field FrontierWords.psi T z
  have h (v : List Term) (p : Pair) :
      interpret L (v.map (fun t=>(t.1,plusPair t.2 p)))=interpret L v*sample L p := by
    induction v with
    | nil => simp [interpret]
    | cons c v ih =>
      simp only [interpret,List.map_cons,List.sum_cons,add_mul] at ih ⊢
      rw [ih]; simp [weighted,sample_mul,mul_assoc]
  rw [lfTerms,h,wordPair,sample_mul,sample_swap]
  rw [show interpret L (kernelTerms m a.bin b.bin)=_ from kernel_value T z m a.bin b.bin]
end Frontier318
end
