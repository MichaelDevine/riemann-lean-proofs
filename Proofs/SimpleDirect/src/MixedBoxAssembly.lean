/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The finite table and the physical marked kernels evaluate the same
   continuous function on every one- and two-letter box. -/
import MixedSideRows

noncomputable section
open MeasureTheory
open scoped ContinuousMap
namespace FortyBoxPhysicalWords
open FortyBoxMarked FortyBoxMarked.Mixed

def oneRow (l : Label) (n : ℕ) : C(ℝ,ℝ) :=
  assemble l n (fun s a m => (L0 a m) • R1 s) -
  assemble l n (fun s a m => (R0 s) • L1 a m)

def twoRow (l : Label) (n : ℕ) : C(ℝ×ℝ,ℝ) :=
  assemble l n (fun s a m => (L0 a m) • R2 s) -
  assemble l n (fun s a m => tensor (L1 a m) (R1 s)) -
  assemble l n (fun s a m => tensor (R1 s) (L1 a m)) +
  assemble l n (fun s a m => (R0 s) • L2 a m)

theorem assemble_at {Y : Type*} [TopologicalSpace Y] (l : Label) (n : ℕ)
    (F : Slot→Label→ℕ→C(Y,ℝ)) (x : Y) :
    (assemble l n F) x = assemble l n (fun s a m => F s a m x) :=
  map_assemble (point x) l n F

theorem sub_zero (l : Label) (n : ℕ) (v z : ℝ) :
    let ψ := (M40Ordinary.psi:ℝ)
    subsetValue l (fun _=>0) n 0 (ψ*v) (ψ^2*z) =
      assemble l n (fun s a m=>L0 a m * rightR ψ v z s) := by
  simpa only [mul_zero,L0,mul_comm (rightR _ _ _ _)] using
    subset_assemble l n (fun _=>0) 0 v z le_rfl

theorem sub_one (l : Label) (n : ℕ) (x v z : ℝ) (hx : 0≤x) :
    let ψ := (M40Ordinary.psi:ℝ)
    subsetValue l (fun p=>(ψ*x)^p) n (ψ*x) (ψ*v) (ψ^2*z) =
      assemble l n (fun s a m=>rightR ψ v z s * L1 a m x) := by
  simpa only [mul_pow,L1,ContinuousMap.coe_mk] using subset_assemble l n (fun p=>x^p) x v z hx

theorem sub_two (l : Label) (n : ℕ) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    let ψ := (M40Ordinary.psi:ℝ)
    subsetValue l (fun p=>(ψ*x)^p+(ψ*y)^p) n (ψ*x+ψ*y) 0 0 =
      assemble l n (fun s a m=>R0 s * L2 a m (x,y)) := by
  simpa only [mul_pow,mul_add,mul_zero,R0,L2,ContinuousMap.coe_mk] using
    subset_assemble l n (fun p=>x^p+y^p) (x+y) 0 0 (add_nonneg hx hy)

theorem formOne_row (l : Label) (n : ℕ) (x : ℝ) (hx : 0≤x) :
    formOne l n ((M40Ordinary.psi:ℝ)*x) = oneRow l n x := by
  let ψ := (M40Ordinary.psi:ℝ)
  have H := sub_zero l n x (x^2)
  have K := sub_one l n x 0 0 hx
  dsimp only at H K
  simp only [mul_zero,mul_pow] at K
  simp only [formOne,mul_pow,H,K,oneRow,ContinuousMap.sub_apply,assemble_at,ContinuousMap.smul_apply,smul_eq_mul,R1,R0,ContinuousMap.coe_mk]

theorem formTwo_row (l : Label) (n : ℕ) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    formTwo l n ((M40Ordinary.psi:ℝ)*x) ((M40Ordinary.psi:ℝ)*y) = twoRow l n (x,y) := by
  let ψ := (M40Ordinary.psi:ℝ)
  have H := sub_zero l n (x+y) (x^2+y^2)
  have K := sub_one l n x y (y^2) hx
  have M := sub_one l n y x (x^2) hy
  have N := sub_two l n x y hx hy
  dsimp only at H K M N
  simp only [mul_add,mul_pow] at H K M N
  simp only [formTwo,mul_pow,H,K,M,N,twoRow,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    assemble_at,ContinuousMap.smul_apply,smul_eq_mul,tensor,R2,R1,ContinuousMap.coe_mk,
    mul_comm (L1 _ _ x)]

theorem oneRow_eval (a : ℕ) (l : Label) (n : ℕ) :
    cellFunctional a (oneRow l n)=(M40Mixed.mixed (listOfLabel l) (n+1) (.one a):ℝ) := by
  simp only [oneRow,map_sub,map_assemble,map_smul,smul_eq_mul,L0_eval,R0_eval,R1_eval,L1_eval,
    mul_comm (leftQ [] _ _:ℝ),assemble_table [] [a] l n (by simp),assemble_table [a] [] l n (by simp),M40Mixed.mixed,Rat.cast_sub]

theorem twoRow_eval (a b : ℕ) (ha : a<80) (hb : b<80) (l : Label) (n : ℕ) :
    rectFunctional a b (twoRow l n)=(M40Mixed.mixed (listOfLabel l) (n+1) (.two a b):ℝ) := by
  have li (c : ℕ) (u : Label) (m : ℕ) : cell c (L1 u m)=(leftQ [c] u m:ℝ) := L1_eval c u m
  have ri (c : ℕ) (s : Slot) : cell c (R1 s)=(rightQ [c] s:ℝ) := R1_eval c s
  simp only [twoRow,map_add,map_sub,map_assemble,map_smul,smul_eq_mul,L0_eval,R0_eval,R2_eval,
    L2_eval _ _ ha hb,eval_tensor,li,ri,mul_comm (leftQ [] _ _:ℝ),mul_comm (leftQ [a] _ _:ℝ),
    assemble_table [] [a,b] l n (by simp),assemble_table [a] [b] l n (by simp),
    assemble_table [b] [a] l n (by simp),assemble_table [a,b] [] l n (by simp),M40Mixed.mixed,Rat.cast_sub,Rat.cast_add]

#print axioms formTwo_row
#print axioms twoRow_eval
end FortyBoxPhysicalWords
end
