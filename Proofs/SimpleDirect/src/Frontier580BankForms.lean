/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Rational matrix scatter into the 580 by 580 bank commutes with evaluation on every physical
   word direction. Degree-four companion of `FrontierBankForms`. -/
import Frontier580Assembly
import FrontierTermValue
noncomputable section
open FrontierWords Distinct67
open scoped BigOperators
namespace Frontier580
open Frontier318 (RawWord Pair Term sorted sample weighted interpret value)
set_option linter.unusedSimpArgs false

def evalMatrix4 (A : Matrix N4 N4 ℚ) (L : ℕ→ℂ) :=
  ∑ i,∑ j,(A i j:ℝ)*(sample L (indexedWord4 i,indexedWord4 j)).re
def evalBank4 (x : Bank4) (L : ℕ→ℂ) := evalMatrix4 (atCell4 x) L

theorem bump4_cell (x : Bank4) (i j k l : N4) (c : ℚ) :
    atCell4 (bump4 x i j c) k l=atCell4 x k l+(if i=k ∧ j=l then c else 0) := by
  by_cases a:i=k <;> by_cases b:j=l
  · subst k; subst l; simp [atCell4,bump4,Vector.get_eq_getElem]
  · subst k; have hb:j.val≠l.val:=fun h=>b (Fin.ext h)
    simp [atCell4,bump4,Vector.get_eq_getElem,hb,b]
  · have ha:i.val≠k.val:=fun h=>a (Fin.ext h)
    simp [atCell4,bump4,Vector.get_eq_getElem,ha,a]
  · have ha:i.val≠k.val:=fun h=>a (Fin.ext h)
    simp [atCell4,bump4,Vector.get_eq_getElem,ha,a]

theorem bump4_value (x : Bank4) (L : ℕ→ℂ) (i j : N4) (g : ℚ) :
    evalBank4 (bump4 x i j g) L=evalBank4 x L+(g:ℝ)*(sample L (indexedWord4 i,indexedWord4 j)).re := by
  simp only [evalBank4,evalMatrix4,bump4_cell,Rat.cast_add,add_mul,Finset.sum_add_distrib]
  refine (add_right_inj _).mpr ?_
  have e (k l:N4):
      ((if i=k ∧ j=l then g else 0:ℚ):ℝ)*(sample L (indexedWord4 k,indexedWord4 l)).re=
      if k=i then (if l=j then (g:ℝ)*(sample L (indexedWord4 k,indexedWord4 l)).re else 0) else 0 := by
    by_cases hk:k=i <;> by_cases hl:l=j <;> simp [hk,hl,Ne.symm, eq_comm (a:=i),eq_comm (a:=j)]
  simp only [e,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp

theorem addTerm4_value (x:Bank4) (L:ℕ→ℂ) (g:ℚ) (t:Term) (ht:permitted4 t.2) :
    evalBank4 (addTerm4 g x t) L=evalBank4 x L+(g:ℝ)*(weighted L t).re := by
  rw [addTerm4,bump4_value,index4_correct ht.1 ht.2.1,index4_correct ht.2.2.1 ht.2.2.2]
  have eq (v:RawWord):value L (sorted v)=value L v:=((List.mergeSort_perm v _).map L).prod_eq
  simp [weighted,sample,eq,mul_assoc]

theorem fold_value {A B : Type*} (x : B) (xs : List A) (f : B → A → B)
    (v : B → ℝ) (g : A → ℝ) (h : ∀ b,∀ a∈xs, v (f b a)=v b+g a) :
    v (xs.foldl f x)=v x+(xs.map g).sum := by
  induction xs generalizing x with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons,ih _ (fun b z hz=>h b z (List.mem_cons_of_mem _ hz)),h x a (by simp)]
    simp [add_assoc]

theorem indexSum {E : Type*} [AddCommMonoid E] {n:ℕ} (f : Fin n → E) :
    ((List.finRange n).map f).sum=∑ i,f i := by
  rw [←List.sum_ofFn]; simp [List.finRange,List.map_ofFn,Function.comp_def]

/-- The scatter adds to the bank's value the Gram-weighted sum of the emitted terms. -/
theorem expandG4_value {α : Type} (cs : List α) (g : ℕ → ℕ → ℚ) (emit : α → α → List Term)
    (hc : ∀ i∈cs,∀ j∈cs,∀ t∈emit i j,permitted4 t.2)
    (x : Bank4) (L : ℕ→ℂ) :
    evalBank4 (expandG4 cs g emit x) L=evalBank4 x L+
      ∑ i:Fin cs.length,∑ j:Fin cs.length,(g i.val j.val:ℝ)*
        (interpret L (emit (cs.get i) (cs.get j))).re := by
  let V:=fun x=>evalBank4 x L
  have inner (i j:Fin cs.length) (x:Bank4) :
      V ((emit (cs.get i) (cs.get j)).foldl (addTerm4 (g i.val j.val)) x)=
      V x+(g i.val j.val:ℝ)*(interpret L (emit (cs.get i) (cs.get j))).re := by
    rw [fold_value x _ _ V (fun t=>(g i.val j.val:ℝ)*(weighted L t).re)
      (fun b t ht=>addTerm4_value _ _ _ _ (hc _ (List.get_mem ..) _ (List.get_mem ..) _ ht))]
    congr 1
    induction (emit (cs.get i) (cs.get j)) with
    | nil => simp [interpret]
    | cons t ts ih => simp only [List.map_cons,List.sum_cons,interpret,Complex.add_re,mul_add] at *; rw [ih]
  unfold expandG4
  change V _=_
  rw [fold_value x _ _ V (fun i=>∑ j:Fin cs.length,(g i.val j.val:ℝ)*
      (interpret L (emit (cs.get i) (cs.get j))).re)]
  · rw [indexSum]
  · intro b i _
    rw [fold_value _ _ _ V _ (fun a j _=>inner i j a),indexSum]

theorem eval_empty4 (L:ℕ→ℂ) : evalBank4 emptyBank4 L=0 := by
  simp [evalBank4,evalMatrix4,emptyBank4,atCell4,Vector.get_eq_getElem]

theorem eval_symm4 (x:Bank4) (L:ℕ→ℂ) : evalMatrix4 (symmBank4 x) L=evalBank4 x L := by
  let f:=fun (i j:N4)=>(atCell4 x i j:ℝ)*(sample L (indexedWord4 i,indexedWord4 j)).re
  have rs (i j:N4) : (sample L (indexedWord4 i,indexedWord4 j)).re=(sample L (indexedWord4 j,indexedWord4 i)).re := by
    simp [sample,Complex.mul_re]; ring
  have he (i j:N4) : (symmBank4 x i j:ℝ)*(sample L (indexedWord4 i,indexedWord4 j)).re=
      (f i j+f j i)/2 := by
    unfold symmBank4 f
    push_cast
    rw [←rs i j]
    ring
  simp only [evalMatrix4,he,←Finset.sum_div,Finset.sum_add_distrib]
  change ((∑ i,∑ j,f i j)+(∑ i,∑ j,f j i))/2=∑ i,∑ j,f i j
  rw [Finset.sum_comm (f:=fun i j=>f j i)]
  ring

#print axioms expandG4_value
#print axioms eval_symm4
end Frontier580
end
