/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Rational matrix scatter commutes with evaluation on every physical word direction. -/
import FrontierAssembly
import FrontierSupports
import FrontierTermValue
noncomputable section
open FrontierWords Distinct67
open scoped BigOperators
namespace Frontier318
def evalMatrix (A : Matrix N N ℚ) (L : ℕ→ℂ) :=
  ∑ i,∑ j,(A i j:ℝ)*(sample L (indexedWord i,indexedWord j)).re
def evalBank (x : Bank) (L : ℕ→ℂ) := evalMatrix (atCell x) L

theorem bump_cell (x : Bank) (i j k l : N) (c : ℚ) :
    atCell (bump x i j c) k l=atCell x k l+(if i=k ∧ j=l then c else 0) := by
  by_cases a:i=k <;> by_cases b:j=l
  · subst k; subst l; simp [atCell,bump,Vector.get_eq_getElem]
  · subst k; have hb:j.val≠l.val:=fun h=>b (Fin.ext h)
    simp [atCell,bump,Vector.get_eq_getElem,hb,b]
  · have ha:i.val≠k.val:=fun h=>a (Fin.ext h)
    simp [atCell,bump,Vector.get_eq_getElem,ha,a]
  · have ha:i.val≠k.val:=fun h=>a (Fin.ext h)
    simp [atCell,bump,Vector.get_eq_getElem,ha,a]

theorem bump_value (x : Bank) (L : ℕ→ℂ) (i j : N) (g : ℚ) :
    evalBank (bump x i j g) L=evalBank x L+(g:ℝ)*(sample L (indexedWord i,indexedWord j)).re := by
  simp only [evalBank,evalMatrix,bump_cell,Rat.cast_add,add_mul,Finset.sum_add_distrib]
  congr 1
  have e (k l:N):
      ((if i=k ∧ j=l then g else 0:ℚ):ℝ)*(sample L (indexedWord k,indexedWord l)).re=
      if k=i then (if l=j then (g:ℝ)*(sample L (indexedWord k,indexedWord l)).re else 0) else 0 := by
    by_cases hk:k=i <;> by_cases hl:l=j <;> simp [hk,hl,Ne.symm, eq_comm (a:=i),eq_comm (a:=j)]
  simp only [e,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp

theorem addTerm_value (x:Bank) (L:ℕ→ℂ) (g:ℚ) (t:Term) (ht:permitted t.2) :
    evalBank (addTerm g x t) L=evalBank x L+(g:ℝ)*(weighted L t).re := by
  rw [addTerm,bump_value,index_correct ht.1 ht.2.1,index_correct ht.2.2.1 ht.2.2.2]
  have eq (v:RawWord):value L (sorted v)=value L v:=((List.mergeSort_perm v _).map L).prod_eq
  simp [weighted,sample,eq,Complex.re_ofReal_mul,mul_assoc]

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

theorem expand_value {α : Type} (cs : List α) (u : Rows) (emit : α → α → List Term)
    (hc : ∀ i∈cs,∀ j∈cs,∀ t∈emit i j,permitted t.2)
    (x : Bank) (L : ℕ→ℂ) :
    evalBank (expand cs u emit x) L=evalBank x L+
      ∑ i:Fin cs.length,∑ j:Fin cs.length,(gram u i.val j.val:ℝ)*
        (interpret L (emit (cs.get i) (cs.get j))).re := by
  let V:=fun x=>evalBank x L
  have inner (i j:Fin cs.length) (x:Bank) :
      V ((emit (cs.get i) (cs.get j)).foldl (addTerm (gram u i.val j.val)) x)=
      V x+(gram u i.val j.val:ℝ)*(interpret L (emit (cs.get i) (cs.get j))).re := by
    rw [fold_value x _ _ V (fun t=>(gram u i.val j.val:ℝ)*(weighted L t).re)
      (fun b t ht=>addTerm_value _ _ _ _ (hc _ (List.get_mem ..) _ (List.get_mem ..) _ ht))]
    congr 1
    induction (emit (cs.get i) (cs.get j)) with
    | nil => simp [interpret]
    | cons t ts ih => simp only [List.map_cons,List.sum_cons,interpret,Complex.add_re,mul_add] at *; rw [ih]
  unfold expand
  change V _=_
  rw [fold_value x _ _ V (fun i=>∑ j:Fin cs.length,(gram u i.val j.val:ℝ)*
      (interpret L (emit (cs.get i) (cs.get j))).re)]
  · rw [indexSum]
  · intro b i _
    rw [fold_value _ _ _ V _ (fun a j _=>inner i j a),indexSum]
end Frontier318
end
