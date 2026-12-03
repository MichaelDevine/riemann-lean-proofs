/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Integer characters of the degree-four integer banks: evaluation of a bank at integer letter
   values, and its additivity under the block scatter. Degree-four companion of
   `Frontier318Character`. -/
import Frontier580IntBridge
namespace Frontier580Character
open Frontier580 FrontierWords BigOperators
open Frontier318 (RawWord Pair Term Column sorted plusPair swap normal wordPair lfTerms cutTerms kernelTerms)

theorem indexSum {E : Type*} [AddCommMonoid E] {n:ℕ} (f : Fin n → E) :
    ((List.finRange n).map f).sum=∑ i,f i := by
  rw [←List.sum_ofFn]; simp [List.finRange,List.map_ofFn,Function.comp_def]

def mon (x:ℕ→ℤ) (w:RawWord) : ℤ := (w.map x).prod
def sample (x y:ℕ→ℤ) (p:Pair) := mon x p.1*mon y p.2
def valueTerm (x y:ℕ→ℤ) (t:Term) := intWeight t.1*sample x y t.2
def valueTerms (x y:ℕ→ℤ) (ts:List Term) := (ts.map (valueTerm x y)).sum
def charge (x y:ℕ→ℤ) (v:IntBank4) :=
  ∑i:N4,∑j:N4,icell4 v i j*sample x y (indexedWord4 i,indexedWord4 j)
theorem char_sort (x:ℕ→ℤ) (w:RawWord) : mon x (sorted w)=mon x w :=
  ((List.mergeSort_perm w _).map x).prod_eq
theorem sample_plus (x y:ℕ→ℤ) (a b:Pair) :
    sample x y (plusPair a b)=sample x y a*sample x y b := by simp [sample,mon,plusPair]; ring
theorem sample_flip (x y:ℕ→ℤ) (p:Pair) : sample x y (swap p)=sample y x p :=
  mul_comm _ _
theorem charge_bump (x y:ℕ→ℤ) (v:IntBank4) (i j:N4) (w:ℤ) :
    charge x y (ibump4 v i j w)=charge x y v+w*sample x y (indexedWord4 i,indexedWord4 j) := by
  simp only [charge,ibump4_cell,add_mul,Finset.sum_add_distrib]
  refine (add_right_inj _).mpr ?_
  have e (k l:N4) :
      (if i=k ∧ j=l then w else 0)*sample x y (indexedWord4 k,indexedWord4 l)=
       if k=i then (if l=j then w*sample x y (indexedWord4 i,indexedWord4 j) else 0) else 0 := by
    by_cases a:k=i <;> by_cases b:l=j <;> simp [a,b,Ne.symm,eq_comm (a:=i),eq_comm (a:=j)]
  simp only [e,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp
theorem charge_term (x y:ℕ→ℤ) (g:ℤ) (v:IntBank4) (t:Term) (ht:permitted4 t.2) :
    charge x y (iadd4 g v t)=charge x y v +g*valueTerm x y t := by
  rw [iadd4,charge_bump,index4_correct ht.1 ht.2.1,index4_correct ht.2.2.1 ht.2.2.2]
  simp only [sample,char_sort,valueTerm]
  ring
theorem fold_charge {A B : Type*} (x : B) (xs : List A) (f : B → A → B)
    (v : B → ℤ) (g : A → ℤ) (h : ∀ b,∀ a∈xs, v (f b a)=v b+g a) :
    v (xs.foldl f x)=v x+(xs.map g).sum := by
  induction xs generalizing x with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons,ih _ (fun b z hz=>h b z (List.mem_cons_of_mem _ hz)),h x a (by simp)]
    simp [add_assoc]
theorem charge_expand {α : Type} (cs : List α) (u : Rows) (emit : α → α → List Term)
    (hc : ∀ i∈cs,∀ j∈cs,∀ t∈emit i j,permitted4 t.2) (v:IntBank4) (x y:ℕ→ℤ) :
    charge x y (iexpand4 cs u emit v)=charge x y v+
      ∑i:Fin cs.length,∑j:Fin cs.length,intGram u i.val j.val*
        valueTerms x y (emit (cs.get i) (cs.get j)) := by
  let V:=charge x y
  have inner (i j:Fin cs.length) (v:IntBank4) :
      V ((emit (cs.get i) (cs.get j)).foldl (iadd4 (intGram u i.val j.val)) v)=
      V v+intGram u i.val j.val*valueTerms x y (emit (cs.get i) (cs.get j)) := by
    rw [fold_charge v _ _ V (fun t=>intGram u i.val j.val*valueTerm x y t)
      (fun b t ht=>charge_term x y _ b t (hc _ (List.get_mem ..) _ (List.get_mem ..) _ ht))]
    congr 1
    induction (emit (cs.get i) (cs.get j)) with
    | nil=>simp [valueTerms]
    | cons t ts ih=>simp only [List.map_cons,List.sum_cons,valueTerms,mul_add] at *; rw [ih]
  unfold iexpand4
  change V _=_
  rw [fold_charge v _ _ V (fun i=>∑j:Fin cs.length,intGram u i.val j.val*
      valueTerms x y (emit (cs.get i) (cs.get j)))]
  · rw [indexSum]
  · intro b i _
    rw [fold_charge _ _ _ V _ (fun a j _=>inner i j a),indexSum]
theorem lf_eval (m:ℕ) (x y:ℕ→ℤ) (a b:Column) :
    valueTerms x y (lfTerms m a b)=valueTerms x y (kernelTerms m a.bin b.bin)*
      sample x y (normal a)*sample y x (normal b) := by
  have f (ts:List Term) (p:Pair) :
      valueTerms x y (ts.map (fun t=>(t.1,plusPair t.2 p)))=valueTerms x y ts*sample x y p := by
    induction ts with
    | nil=>simp [valueTerms]
    | cons t ts ih=>simp only [valueTerms,List.map_cons,List.sum_cons] at ih ⊢
                    rw [ih]; simp only [valueTerm,sample_plus]; ring
  rw [lfTerms,f,wordPair,sample_plus,sample_flip]
  ring
theorem cut_eval (x y:ℕ→ℤ) (a b:Pair) :
    valueTerms x y (cutTerms a b)=intWeight 1*sample x y a*sample y x b := by
  simp [valueTerms,cutTerms,valueTerm,sample,mon]; ring
#print axioms charge_expand
#print axioms cut_eval
end Frontier580Character
