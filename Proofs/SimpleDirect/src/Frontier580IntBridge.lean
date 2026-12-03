/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   All denominator-cleared structural entries of the degree-four blocks equal the exact rational
   bank entries. Degree-four companion of `FrontierIntBridge`, for any positive row scale `D`
   and any block list: `symInt4 (ints4 m bs) i j = denom4 D * symmBank4 (assemble4 D m bs) i j`. -/
import Frontier580IntAssembly
namespace Frontier580
open FrontierWords
open Frontier318 (RawWord Pair Term Column lfTerms cutTerms)

def agrees4 (D : ℕ) (x : Bank4) (v : IntBank4) : Prop :=
  ∀ k l,(denom4 D:ℚ)*atCell4 x k l=2*(icell4 v k l:ℚ)

theorem izero_agrees4 (D : ℕ) : agrees4 D emptyBank4 izero4 := by
  intro k l; simp [emptyBank4,izero4,atCell4,icell4,Vector.get_eq_getElem]

theorem atCell4_bump (x : Bank4) (i j k l : N4) (c : ℚ) :
    atCell4 (bump4 x i j c) k l=atCell4 x k l+(if i=k ∧ j=l then c else 0) := by
  by_cases a:i=k <;> by_cases b:j=l
  · subst k; subst l; simp [atCell4,bump4,Vector.get_eq_getElem]
  · subst k; have hb:j.val≠l.val:=fun h=>b (Fin.ext h)
    simp [atCell4,bump4,Vector.get_eq_getElem,hb,b]
  · have ha:i.val≠k.val:=fun h=>a (Fin.ext h)
    simp [atCell4,bump4,Vector.get_eq_getElem,ha,a]
  · have ha:i.val≠k.val:=fun h=>a (Fin.ext h)
    simp [atCell4,bump4,Vector.get_eq_getElem,ha,a]

theorem ibump4_cell (x : IntBank4) (i j k l : N4) (c : ℤ) :
    icell4 (ibump4 x i j c) k l=icell4 x k l+(if i=k ∧ j=l then c else 0) := by
  by_cases a:i=k <;> by_cases b:j=l
  · subst k; subst l; simp [icell4,ibump4,Vector.get_eq_getElem]
  · subst k; have hb:j.val≠l.val:=fun h=>b (Fin.ext h)
    simp [icell4,ibump4,Vector.get_eq_getElem,hb,b]
  · have ha:i.val≠k.val:=fun h=>a (Fin.ext h)
    simp [icell4,ibump4,Vector.get_eq_getElem,ha,a]
  · have ha:i.val≠k.val:=fun h=>a (Fin.ext h)
    simp [icell4,ibump4,Vector.get_eq_getElem,ha,a]

theorem bump_agrees4 {D : ℕ} (hD : 0 < D) {x:Bank4} {v:IntBank4} (hx:agrees4 D x v) (t:Term) (b:ℤ)
    (ht:integralTerm t) :
    agrees4 D (addTerm4 ((b:ℚ)/((D:ℚ)*(D:ℚ))) x t) (iadd4 b v t) := by
  intro k l
  rw [addTerm4,iadd4,atCell4_bump,ibump4_cell,mul_add]
  have hd : (D:ℚ)≠0 := Nat.cast_ne_zero.mpr hD.ne'
  by_cases h:index4 t.2.1=k ∧ index4 t.2.2=l
  · rw [if_pos h,if_pos h,Int.cast_add,Int.cast_mul,mul_add,←hx]
    change (intWeight t.1:ℚ)=_ at ht
    rw [ht]
    unfold denom4
    push_cast
    field_simp
  · simpa only [h,ite_false,Int.cast_add,Int.cast_zero,mul_zero,add_zero] using hx k l

theorem paired_fold {A B C : Type*} (rel : A → B → Prop) (f : A → C → A) (g : B → C → B)
    (xs : List C) (a:A) (b:B) (hr:rel a b)
    (step : ∀ x y,rel x y → ∀ z∈xs,rel (f x z) (g y z)) :
    rel (xs.foldl f a) (xs.foldl g b) := by
  induction xs generalizing a b with
  | nil => exact hr
  | cons z zs ih =>
    exact ih _ _ (step _ _ hr z (by simp)) (fun x y hh t ht=>step _ _ hh _ (List.mem_cons_of_mem _ ht))

theorem expand_agrees4 {D : ℕ} (hD : 0 < D) {α : Type} (cs : List α) (u : Rows)
    (emit : α → α → List Term)
    (hc : ∀ i∈cs,∀ j∈cs,∀ t∈emit i j,integralTerm t)
    {x:Bank4} {v:IntBank4} (hr:agrees4 D x v) :
    agrees4 D (expandG4 cs (gramAt D u) emit x) (iexpand4 cs u emit v) := by
  apply paired_fold (agrees4 D) _ _ _ _ _ hr
  intro a b hab i _
  apply paired_fold (agrees4 D) _ _ _ _ _ hab
  intro a b hab j _
  apply paired_fold (agrees4 D) _ _ _ _ _ hab
  intro a b hab t ht
  exact bump_agrees4 hD hab t (intGram u i.val j.val) (hc _ (List.get_mem ..) _ (List.get_mem ..) _ ht)

theorem scatter_agrees4 {D : ℕ} (hD : 0 < D) (m:ℕ) (hm:m < 3) (b:Block4) {x:Bank4} {v:IntBank4}
    (hr:agrees4 D x v) : agrees4 D (scatter4 D m x b) (iscatter4 m v b) := by
  cases b with
  | mk sh u =>
    cases sh with
    | lf4 B => exact expand_agrees4 hD _ _ _ (fun i hi j hj=>integral_lf4 m hm i j hi hj) hr
    | cut4 s => exact expand_agrees4 hD _ _ _ (fun i _ j _=>integral_cut4 i j) hr

theorem assemble_agrees4 {D : ℕ} (hD : 0 < D) (m:ℕ) (hm:m < 3) (bs:List Block4) :
    agrees4 D (assemble4 D m bs) (ints4 m bs) :=
  paired_fold (agrees4 D) _ _ _ _ _ (izero_agrees4 D) (fun _ _ h b _=>scatter_agrees4 hD m hm b h)

/-- The symmetrized integer bank is the symmetrized rational bank times `denom4 D`. -/
theorem symInt4_eq {D : ℕ} (hD : 0 < D) (m:ℕ) (hm:m < 3) (bs:List Block4) (i j:N4) :
    (symInt4 (ints4 m bs) i j:ℚ)=(denom4 D:ℚ)*symmBank4 (assemble4 D m bs) i j := by
  have h:=assemble_agrees4 hD m hm bs
  change ((icell4 (ints4 m bs) i j+icell4 (ints4 m bs) j i:ℤ):ℚ)=
    (denom4 D:ℚ)*((atCell4 (assemble4 D m bs) i j+atCell4 (assemble4 D m bs) j i)/2)
  push_cast
  linear_combination -(h i j)/2-(h j i)/2

#print axioms symInt4_eq
end Frontier580
