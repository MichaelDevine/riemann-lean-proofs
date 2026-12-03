/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   All denominator-cleared structural entries equal the exact rational moment operators. -/
import FrontierIntAssembly
import FrontierBankForms
namespace Frontier318
def agrees (x : Bank) (v : IntBank) : Prop :=
  ∀ k l,(denom:ℚ)*atCell x k l=2*(icell v k l:ℚ)

theorem izero_agrees : agrees emptyBank izero := by
  intro k l; simp [emptyBank,izero,atCell,icell,Vector.get_eq_getElem]

theorem ibump_cell (x : IntBank) (i j k l : N) (c : ℤ) :
    icell (ibump x i j c) k l=icell x k l+(if i=k ∧ j=l then c else 0) := by
  by_cases a:i=k <;> by_cases b:j=l
  · subst k; subst l; simp [icell,ibump,Vector.get_eq_getElem]
  · subst k; have hb:j.val≠l.val:=fun h=>b (Fin.ext h)
    simp [icell,ibump,Vector.get_eq_getElem,hb,b]
  · have ha:i.val≠k.val:=fun h=>a (Fin.ext h)
    simp [icell,ibump,Vector.get_eq_getElem,ha,a]
  · have ha:i.val≠k.val:=fun h=>a (Fin.ext h)
    simp [icell,ibump,Vector.get_eq_getElem,ha,a]

theorem bump_agrees {x:Bank} {v:IntBank} (hx:agrees x v) (t:Term) (b:ℤ) (ht:integralTerm t) :
    agrees (addTerm ((b:ℚ)/1000000000000) x t) (iadd b v t) := by
  intro k l
  rw [addTerm,iadd,bump_cell,ibump_cell,mul_add]
  by_cases h:index t.2.1=k ∧ index t.2.2=l
  · rw [if_pos h,if_pos h,Int.cast_add,Int.cast_mul,mul_add,←hx]
    change (intWeight t.1:ℚ)=_ at ht
    rw [ht]; ring
  · simpa only [h,ite_false,Int.cast_add,Int.cast_zero,mul_zero,add_zero] using hx k l

theorem paired_fold {A B C : Type*} (rel : A → B → Prop) (f : A → C → A) (g : B → C → B)
    (xs : List C) (a:A) (b:B) (hr:rel a b)
    (step : ∀ x y,rel x y → ∀ z∈xs,rel (f x z) (g y z)) :
    rel (xs.foldl f a) (xs.foldl g b) := by
  induction xs generalizing a b with
  | nil => exact hr
  | cons z zs ih =>
    exact ih _ _ (step _ _ hr z (by simp)) (fun x y hh t ht=>step _ _ hh _ (List.mem_cons_of_mem _ ht))

theorem expand_agrees {α : Type} (cs : List α) (u : Rows) (emit : α → α → List Term)
    (hc : ∀ i∈cs,∀ j∈cs,∀ t∈emit i j,integralTerm t)
    {x:Bank} {v:IntBank} (hr:agrees x v) : agrees (expand cs u emit x) (iexpand cs u emit v) := by
  apply paired_fold agrees _ _ _ _ _ hr
  intro a b hab i _
  apply paired_fold agrees _ _ _ _ _ hab
  intro a b hab j _
  apply paired_fold agrees _ _ _ _ _ hab
  intro a b hab t ht
  exact bump_agrees hab t (intGram u i.val j.val) (hc _ (List.get_mem ..) _ (List.get_mem ..) _ ht)

theorem scatter_agrees (m:ℕ) (hm:m < 3) (b:Block) {x:Bank} {v:IntBank} (hr:agrees x v) :
    agrees (scatter m x b) (iscatter m v b) := by
  cases b with
  | mk sh u =>
    cases sh with
    | lf B => exact expand_agrees _ _ _ (fun i hi j hj=>integral_lf m hm i j hi hj) hr
    | cut s => exact expand_agrees _ _ _ (fun i _ j _=>integral_cut i j) hr

theorem assemble_agrees (m:ℕ) (hm:m < 3) (bs:List Block) :
    agrees (assemble m bs) (ints m bs) :=
  paired_fold agrees _ _ _ _ _ izero_agrees (fun _ _ h b _=>scatter_agrees m hm b h)

theorem yInt_eq (i j:N) : (yInt i j:ℚ)=(denom:ℚ)*Y i j := by
  have h:=assemble_agrees 1 (by decide) yBlocks
  change agrees yBank iYBank at h
  change (icell iYBank i j+icell iYBank j i:ℤ)=(denom:ℚ)*((atCell yBank i j+atCell yBank j i)/2)
  push_cast
  linear_combination -(h i j)/2-(h j i)/2

theorem zInt_eq (i j:N) : (zInt i j:ℚ)=(denom:ℚ)*Z i j := by
  have h:=assemble_agrees 2 (by decide) zBlocks
  change agrees zBank iZBank at h
  change (icell iZBank i j+icell iZBank j i:ℤ)=(denom:ℚ)*((atCell zBank i j+atCell zBank j i)/2)
  push_cast
  linear_combination -(h i j)/2-(h j i)/2
#print axioms yInt_eq
#print axioms zInt_eq
end Frontier318
