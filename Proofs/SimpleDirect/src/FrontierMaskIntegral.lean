/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Closed monomial/cutoff cubature, with arbitrary active and spectator axes. -/
import FrontierCubeDilation
import FrontierBoxRecursion
noncomputable section
open MeasureTheory FrontierWords FrontierMixedTable
open scoped BigOperators
namespace FrontierCubature

theorem cm_integral (c k:ℕ) : (∫ x in left c..right c,affine c x*x^k)=(cm c k:ℝ) := by
  let l:ℝ:=ep c 0
  let b:ℝ:=poly1 c
  let a:ℝ:=(poly0 c 0:ℝ)-b*l
  have aff (x:ℝ): affine c x*x^k=a*x^k+b*x^(k+1):=by
    have h:=affine_translate c 0 (x-l)
    rw [show (ep c 0:ℝ)+(x-l)=x by dsimp [l];ring] at h
    rw [h];dsimp [a,b,l];ring
  simp_rw [aff]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul,integral_pow]
  simp only [cm,primitive,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,
    Rat.cast_one,ep_zero,ep_one]
  dsimp only [a,b,l]
  rw [ep_zero]
  push_cast
  ring

def selected : (d:ℕ)→(Fin d→ℕ)→(Fin d→ℕ)→(Fin d→Bool)→List WP
 | 0,_,_,_=>[]
 | d+1,c,p,s=>
   let q:=selected d (fun i=>c i.succ) (fun i=>p i.succ) (fun i=>s i.succ)
   if s 0 then (c 0,p 0)::q else q
def spectators : (d:ℕ)→(Fin d→ℕ)→(Fin d→ℕ)→(Fin d→Bool)→ℚ
 | 0,_,_,_=>1
 | d+1,c,p,s=>(if s 0 then 1 else cm (c 0) (p 0))*spectators d (fun i=>c i.succ) (fun i=>p i.succ) (fun i=>s i.succ)
def active {d:ℕ} (s:Fin d→Bool) (t:Fin d→ℝ):ℝ:=∑ i,if s i then t i else 0
def mon {d:ℕ} (p:Fin d→ℕ) (t:Fin d→ℝ):ℝ:=∏i,t i^p i

theorem rectangle_scale {n:ℕ} (a:Fin n→ℕ) (F:(Fin n→ℝ)→ℝ) (k:ℝ):
    rectangle n a (fun u=>k*F u)=k*rectangle n a F:=by
  induction n with
  | zero=>rfl
  | succ n h=>
    dsimp only [rectangle]
    simp_rw [h (fun i=>a i.succ) (fun v=>F (Fin.cons _ v))]
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro t _;ring

theorem mon_mask {d:ℕ} (c p:Fin d→ℕ) (s:Fin d→Bool) (r:ℝ) (j:ℕ):
    rectangle d c (fun t=>mon p t*ramp j r (active s t))=
      (spectators d c p s:ℝ)*boxInt (selected d c p s) j r := by
  induction d generalizing r with
  | zero=>simp [rectangle,active,spectators,selected,mon,boxInt]
  | succ d ih=>
    let C:=fun i:Fin d=>c i.succ
    let P:=fun i:Fin d=>p i.succ
    let S:=fun i:Fin d=>s i.succ
    have sub (x:ℝ) : (fun v:Fin d→ℝ=>mon p (Fin.cons x v)*ramp j r (active s (Fin.cons x v)))=
        fun v=>x^(p 0)*(mon P v*ramp j (r-(if s 0 then x else 0)) (active S v)) := by
      funext v;unfold mon active ramp;rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ];dsimp only [S,P]
      rw [show r-((if s 0 then x else 0)+∑i,if s i.succ then v i else 0)=
            r-(if s 0 then x else 0)-(∑i,if s i.succ then v i else 0) by ring];ring
    have step (x:ℝ) : rectangle d C (fun v=>mon p (Fin.cons x v)*ramp j r (active s (Fin.cons x v)))=
        x^(p 0)*((spectators d C P S:ℝ)*boxInt (selected d C P S) j (r-(if s 0 then x else 0))) := by
      rw [sub x,rectangle_scale,ih C P S]
    change (∫ x in left (c 0)..right (c 0),affine (c 0) x*rectangle d C
      (fun v=>mon p (Fin.cons x v)*ramp j r (active s (Fin.cons x v))))=_
    simp_rw [step]
    cases h:s 0 with
    | false=>
      simp only [h,Bool.false_eq_true,ite_false,sub_zero,selected,spectators,Rat.cast_mul,one_mul]
      rw [←cm_integral,←intervalIntegral.integral_mul_const,←intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr;intro t _;ring
    | true=>
      simp only [h,ite_true,selected,spectators,one_mul,boxInt]
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr;intro t _;ring

theorem atom_integral {d:ℕ} (c p:Fin d→ℕ) (s:Fin d→Bool) (j:ℕ) (hj:0<j):
    rectangle d c (fun t=>mon p t*(2^j*ramp j (1/2) (active s t)))=
      ((spectators d c p s*FrontierMixedTable.trunc (selected d c p s) j:ℚ):ℝ) := by
  have e : (fun t:Fin d→ℝ=>mon p t*(2^j*ramp j (1/2) (active s t)))=
      fun t=>2^j*(mon p t*ramp j (1/2) (active s t)) := by funext t;ring
  rw [e,rectangle_scale,mon_mask,Rat.cast_mul,←trunc_integral _ _ hj];ring

#print axioms mon_mask
end FrontierCubature
end
