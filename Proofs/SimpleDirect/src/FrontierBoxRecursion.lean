/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Iterated integration over any finite list of clipped ten-box coordinates. -/
import FrontierBoxStep

noncomputable section
open MeasureTheory FrontierWords FrontierMixedTable
open scoped BigOperators
namespace FrontierCubature

abbrev Corner := ℚ×ℕ×ℚ
def merge (a b:Corner):Corner:=(a.1+b.1,a.2.1+1+b.2.1,a.2.2*b.2.2)
def evalTerm (j:ℕ) (a:Corner) (r:ℝ) : ℝ :=
  (a.2.2:ℝ)*(j.factorial:ℝ)/((j+a.2.1).factorial:ℝ)*ramp (j+a.2.1) r a.1

theorem eval_cont (j:ℕ) (a:Corner) : Continuous (evalTerm j a) := by
  unfold evalTerm ramp;fun_prop

theorem cast_map_range (f:ℕ→ℝ) (k:ℕ) : ((List.range k).map f).sum=∑ i∈Finset.range k, f i := by
  induction k with
  | zero=>simp
  | succ n ih=>simp [List.range_succ,Finset.sum_range_succ,ih]

theorem lift_face (c p j h i:ℕ) (a:Corner) (r:ℝ) :
    (a.2.2:ℝ)*(j.factorial:ℝ)/((j+a.2.1).factorial:ℝ)*
      ((-1:ℝ)^h*((coef c p h i:ℝ)*(beta i (j+a.2.1):ℝ)*ramp (i+(j+a.2.1)+1) (r-a.1) (ep c h)))=
    evalTerm j (merge (ep c h,i,(-1:ℚ)^h*coef c p h i*(i.factorial:ℚ)) a) r := by
  dsimp only [evalTerm,merge,ramp,beta]
  push_cast
  have hk : j+(i+1+a.2.1)=i+(j+a.2.1)+1:=by omega
  rw [hk,show r-(a.1:ℝ)-(ep c h:ℝ)=r-((ep c h:ℝ)+(a.1:ℝ)) by ring]
  field_simp
  <;> ring

theorem cell_term (w:WP) (j:ℕ) (hj:0<j) (a:Corner) (r:ℝ) :
    (∫ t in left w.1..right w.1,affine w.1 t*t^w.2*evalTerm j a (r-t)) =
      ((face w).map fun u=>evalTerm j (merge u a) r).sum := by
  let A : ℝ := (a.2.2:ℝ)*(j.factorial:ℝ)/((j+a.2.1).factorial:ℝ)
  let k:=j+a.2.1
  have e (t:ℝ):affine w.1 t*t^w.2*evalTerm j a (r-t)=A*(affine w.1 t*t^w.2*ramp k (r-a.1) t):=by
    unfold evalTerm ramp;dsimp only [A,k];rw [show r-t-(a.1:ℝ)=r-(a.1:ℝ)-t by ring];ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,cell_step w.1 w.2 k (by dsimp [k];omega)]
  simp only [face,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.sum_append,List.map_map,
    Function.comp_apply,cast_map_range]
  rw [mul_sub,Finset.mul_sum,Finset.mul_sum]
  have change (h:ℕ) : (∑ i∈Finset.range (w.2+2),evalTerm j
      (merge (ep w.1 h,i,(-1:ℚ)^h*coef w.1 w.2 h i*(i.factorial:ℚ)) a) r)=
      ∑ i∈Finset.range (w.2+2), A*((-1:ℝ)^h*((coef w.1 w.2 h i:ℝ)*(beta i k:ℝ)*ramp (i+k+1) (r-a.1) (ep w.1 h))) := by
    apply Finset.sum_congr rfl;intro i _;exact (lift_face w.1 w.2 j h i a r).symm
  rw [change 0,change 1]
  simp [mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

def boxInt : List WP→ℕ→ℝ→ℝ
  | [],j,r=>ramp j r 0
  | w::ws,j,r=>∫ t in left w.1..right w.1,affine w.1 t*t^w.2*boxInt ws j (r-t)

theorem sum_map_flip {α β:Type*} (xs:List α) (ys:List β) (f:α→β→ℝ):
    (xs.map fun x=>(ys.map (f x)).sum).sum=(ys.map fun y=>(xs.map fun x=>f x y).sum).sum := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    simp only [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil=>simp
    | cons b ys hb=>simp only [List.map_cons,List.sum_cons] at *;linarith

theorem sum_flat {α β : Type*} (xs:List α) (f:α→List β) (g:β→ℝ):
    ((xs.flatMap f).map g).sum=(xs.map fun x=>((f x).map g).sum).sum := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>simp [ih]

theorem boxInt_formula (ws:List WP) (j:ℕ) (hj:0<j) (r:ℝ) :
    boxInt ws j r=((corners ws).map fun a=>evalTerm j a r).sum := by
  induction ws generalizing r with
  | nil=>simp [boxInt,corners,evalTerm,Nat.factorial_ne_zero]
  | cons w ws ih=>
    simp only [boxInt]
    have distribute (as:List Corner) (t:ℝ):
        affine w.1 t*t^w.2*(as.map fun a=>evalTerm j a (r-t)).sum=
          (as.map fun a=>affine w.1 t*t^w.2*evalTerm j a (r-t)).sum :=by
      induction as with
      | nil=>simp
      | cons a as ih'=>simp [mul_add,ih']
    simp_rw [ih,distribute]
    rw [interval_sum (corners ws) (fun a t => affine w.1 t*t^w.2*evalTerm j a (r-t)) _ _ (fun a=>(affine_continuous _ |>.mul (continuous_id.pow _)).mul
      ((eval_cont j a).comp (continuous_const.sub continuous_id)))]
    simp_rw [cell_term w j hj]
    rw [sum_map_flip]
    simp [corners,sum_flat,List.map_map,Function.comp_def,merge]

theorem trunc_integral (ws:List WP) (j:ℕ) (hj:0<j) :
    2^j*boxInt ws j (1/2)=(FrontierMixedTable.trunc ws j:ℝ) := by
  rw [boxInt_formula ws j hj];unfold FrontierMixedTable.trunc
  generalize corners ws=xs
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,mul_add,ih]
    congr 1
    by_cases h:a.1≤1/2
    · rw [if_pos h]
      have h' : (a.1:ℝ)≤1/2 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h
      rw [evalTerm,ramp,max_eq_left (sub_nonneg.mpr h')]
      push_cast
      ring
    · rw [if_neg h,Rat.cast_zero]
      have h' : 1/2≤(a.1:ℝ) := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr (le_of_not_ge h)
      rw [evalTerm,ramp,max_eq_right (sub_nonpos.mpr h'),zero_pow (by omega : j+a.2.1≠0)]; ring

#print axioms trunc_integral
end FrontierCubature
end
