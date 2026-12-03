/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Homogeneous word kernels through four letters, normalized for all repeated channel labels,
   and the agreement of the marked mixed word integral with the rational table entry `mixed`
   for every valid word of at most four letters. Degree-four companion of
   `FrontierHomogeneousWords` and of `FrontierMixedIndexAgreement.word_agreement`; statements
   use `valid q = true` instead of membership in the 318-word list. -/
import FrontierHomogeneousWords
import FrontierGenericJoin
import FrontierQuarticBV
noncomputable section
open MeasureTheory Filter Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed FrontierWords
open FortyBoxGram.Physical
open scoped BigOperators
namespace FrontierCubature

/-- `singleton_value` for any valid word. -/
theorem singleton_value_valid {d:ℕ} (l:Label) (n:ℕ) (q:List ℕ) (hv:valid q=true) (hd:q.length=d)
    (K:(Fin d→ℝ)→ℝ) (hs:(word q).kern=Kern.single d K) (c:Fin d→ℕ)
    (es:List (Equiv.Perm (Fin d))) (he:es.length=d.factorial)
    (hK:∀u,(psi:ℝ)⁻¹^d*K (fun i=>u i/(psi:ℝ))=(es.map fun e=>cells (psi:ℝ) (fun i=>c (e i)) u).sum):
    wordIntegral l n q=unsigned l n c:=by
  have hp:0<(psi:ℝ):=by norm_num [psi]
  have ht:0<(FrontierMixedTable.θ:ℝ):=by norm_num [FrontierMixedTable.θ,psi]
  have reg:=WPB.word_kern_dilate_regular (psi:ℝ) hp _ (admissible_valid hv).1
  unfold wordIntegral
  rw [Finset.sum_eq_single d, FrontierMarked.externalIntegral ht l n (reg.reg _)]
  · simp only [hs,Kern.dilate,WPB.WK.single_f_self,hK]
    rw [perm_average,he];field_simp
  · intro k _ hk
    rw [FrontierMarked.externalIntegral ht l n (reg.reg _)]
    simp [hs,Kern.dilate,WPB.WK.single_f_ne _ hk]
  · simp [degree,hd]

def mk4 (f g:Fin 4→Fin 4) (h1:∀i,g (f i)=i) (h2:∀i,f (g i)=i) : Equiv.Perm (Fin 4) := ⟨f,g,h1,h2⟩

/-- The 24 orderings of four coordinates. -/
def perm4 : List (Equiv.Perm (Fin 4)) := [
  mk4 ![0,1,2,3] ![0,1,2,3] (by decide) (by decide),
  mk4 ![0,1,3,2] ![0,1,3,2] (by decide) (by decide),
  mk4 ![0,2,1,3] ![0,2,1,3] (by decide) (by decide),
  mk4 ![0,2,3,1] ![0,3,1,2] (by decide) (by decide),
  mk4 ![0,3,1,2] ![0,2,3,1] (by decide) (by decide),
  mk4 ![0,3,2,1] ![0,3,2,1] (by decide) (by decide),
  mk4 ![1,0,2,3] ![1,0,2,3] (by decide) (by decide),
  mk4 ![1,0,3,2] ![1,0,3,2] (by decide) (by decide),
  mk4 ![1,2,0,3] ![2,0,1,3] (by decide) (by decide),
  mk4 ![1,2,3,0] ![3,0,1,2] (by decide) (by decide),
  mk4 ![1,3,0,2] ![2,0,3,1] (by decide) (by decide),
  mk4 ![1,3,2,0] ![3,0,2,1] (by decide) (by decide),
  mk4 ![2,0,1,3] ![1,2,0,3] (by decide) (by decide),
  mk4 ![2,0,3,1] ![1,3,0,2] (by decide) (by decide),
  mk4 ![2,1,0,3] ![2,1,0,3] (by decide) (by decide),
  mk4 ![2,1,3,0] ![3,1,0,2] (by decide) (by decide),
  mk4 ![2,3,0,1] ![2,3,0,1] (by decide) (by decide),
  mk4 ![2,3,1,0] ![3,2,0,1] (by decide) (by decide),
  mk4 ![3,0,1,2] ![1,2,3,0] (by decide) (by decide),
  mk4 ![3,0,2,1] ![1,3,2,0] (by decide) (by decide),
  mk4 ![3,1,0,2] ![2,1,3,0] (by decide) (by decide),
  mk4 ![3,1,2,0] ![3,1,2,0] (by decide) (by decide),
  mk4 ![3,2,0,1] ![2,3,1,0] (by decide) (by decide),
  mk4 ![3,2,1,0] ![3,2,1,0] (by decide) (by decide)]

theorem normalized0v (l:Label) (n:ℕ):
    wordIntegral l n []=rectangle 0 ![] (complete l n):=by
  have H:(word []).kern=Kern.single 0 (fun _=>1):=by
    ext d u;by_cases h:d=0
    · subst d;simp [word,Word.kern,Kern.one_f,WPB.WK.single_f_self]
    · simp [word,Word.kern,Kern.one_f,WPB.WK.single_f_ne _ h,h]
  rw [←unsigned_complete, singleton_value_valid l n [] (by decide) rfl _ H ![] perm0 (by change perm0.length=(0:ℕ).factorial;decide)]
  intro u;simp [perm0,cells]

theorem normalized1v (l:Label) (n a:ℕ) (hv:valid [a]=true):
    wordIntegral l n [a]=rectangle 1 ![a] (complete l n):=by
  rw [←unsigned_complete,singleton_value_valid l n [a] hv rfl _ (kernel_one a) ![a] perm1 (by change perm1.length=(1:ℕ).factorial;decide)]
  intro u;simp [perm1,cells,scaled]

theorem normalized2v (l:Label) (n a b:ℕ) (hv:valid [a,b]=true):
    wordIntegral l n [a,b]=rectangle 2 ![a,b] (complete l n):=by
  rw [←unsigned_complete,singleton_value_valid l n [a,b] hv rfl _ (kernel_two a b) ![a,b] perm2 (by change perm2.length=(2:ℕ).factorial;decide)]
  intro u;simp [perm2,cells,scaled,Fin.prod_univ_succ,pairTaper];ring

theorem normalized3v (l:Label) (n a b c:ℕ) (hv:valid [a,b,c]=true):
    wordIntegral l n [a,b,c]=rectangle 3 ![a,b,c] (complete l n):=by
  rw [←unsigned_complete,singleton_value_valid l n [a,b,c] hv rfl _ (kernel_three a b c) ![a,b,c] perm3 (by change perm3.length=(3:ℕ).factorial;decide)]
  intro u;simp [perm3,cells,scaled,FrontierMarked.triple,Fin.prod_univ_succ,Equiv.swap_apply_def];ring

theorem normalized4 (l:Label) (n a b c d:ℕ) (hv:valid [a,b,c,d]=true):
    wordIntegral l n [a,b,c,d]=rectangle 4 ![a,b,c,d] (complete l n):=by
  rw [←unsigned_complete,singleton_value_valid l n [a,b,c,d] hv rfl _ (kernel_four a b c d) ![a,b,c,d] perm4 (by change perm4.length=(4:ℕ).factorial;decide)]
  intro u
  simp [perm4,mk4,cells,scaled,FrontierMarked.quad,FrontierMarked.triple,Fin.prod_univ_four]
  ring

private theorem ofFn0 : List.ofFn (![]:Fin 0→ℕ)=[] := by simp
private theorem ofFn1 (a:ℕ) : List.ofFn ![a]=[a] := by simp [List.ofFn_succ]
private theorem ofFn2 (a b:ℕ) : List.ofFn ![a,b]=[a,b] := by simp [List.ofFn_succ]
private theorem ofFn3 (a b c:ℕ) : List.ofFn ![a,b,c]=[a,b,c] := by simp [List.ofFn_succ]

/-- The marked mixed word integral is the rational table entry, for every valid word of at most
four letters. -/
theorem word_agreement4 (l:Label) (n:ℕ) (q:List ℕ) (hv:valid q=true) (hq:q.length≤4):
    wordIntegral l n q=(FrontierMixedTable.mixed (listOfLabel l) (n+1) q:ℝ) := by
  match q, hv, hq with
  | [], _, _ => rw [normalized0v l n,join_gen l n ![],ofFn0]
  | [a], hv, _ => rw [normalized1v l n a hv,join_gen l n ![a],ofFn1]
  | [a,b], hv, _ => rw [normalized2v l n a b hv,join_gen l n ![a,b],ofFn2]
  | [a,b,c], hv, _ => rw [normalized3v l n a b c hv,join_gen l n ![a,b,c],ofFn3]
  | [a,b,c,d], hv, _ => rw [normalized4 l n a b c d hv];exact join4 l n ![a,b,c,d]
  | _::_::_::_::_::_, _, hq => simp at hq; omega

/-- RH-only mixed zero mean with the rational limit: a valid labelled monomial detector against a
valid word of at most four letters has moment limit `mixed`. -/
theorem actual_mixed_rational4 (rh:RiemannHypothesis) (wt:BHB.Weight) (l:Label) (hl:ValidLabel l)
    (n:ℕ) {q:List ℕ} (hv:valid q=true) (hq:q.length≤4) :
    MomentLimit wt.toHeightWeight (fun T z=>(physicalDetector l (X^(n+1)) (psi/2:ℚ) T z*
      star ((word q).eval (psi:ℝ) T z)).re)
      (FrontierMixedTable.mixed (listOfLabel l) (n+1) q:ℝ) := by
  rw [←word_agreement4 l n q hv hq]
  exact actual_mixed4 rh wt l hl n hv hq

#print axioms normalized4
#print axioms word_agreement4
#print axioms actual_mixed_rational4
end FrontierCubature
end
