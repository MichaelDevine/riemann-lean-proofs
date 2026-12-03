/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Physical shared/complement row functionals in dimensions zero, one and two. -/
import MixedPartLift
import MixedRectangleFunctional

noncomputable section
open MeasureTheory
open scoped ContinuousMap
namespace FortyBoxPhysicalWords
open FortyBoxMarked FortyBoxMarked.Mixed

def cellFunctional (c : ℕ) : C(ℝ,ℝ)→ₗ[ℝ]ℝ where
  toFun f := cell c f
  map_add' f g := cell_add _ f.continuous g.continuous
  map_smul' k f := cell_const_mul _ _ _

def point {Y : Type*} [TopologicalSpace Y] (x : Y) : C(Y,ℝ)→ₗ[ℝ]ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def L0 (a : Label) (m : ℕ) : ℝ := markR (fun _=>0) a * ramp (m+1) 0
def L1 (a : Label) (m : ℕ) : C(ℝ,ℝ) := ⟨fun x => markR (fun p=>x^p) a*ramp (m+1) x,
  by have hc:=ramp_cont m; cases a <;> unfold markR <;> fun_prop⟩
def L2 (a : Label) (m : ℕ) : C(ℝ×ℝ,ℝ) := ⟨fun z => markR (fun p=>z.1^p+z.2^p) a*ramp (m+1) (z.1+z.2),
  by have hc:=ramp_cont m; cases a <;> unfold markR <;> fun_prop⟩
def R0 (s : Slot) : ℝ := rightR (M40Ordinary.psi:ℝ) 0 0 s
def R1 (s : Slot) : C(ℝ,ℝ) := ⟨fun x=>rightR (M40Ordinary.psi:ℝ) x (x^2) s,
  by cases s <;> unfold rightR <;> fun_prop⟩
def R2 (s : Slot) : C(ℝ×ℝ,ℝ) := ⟨fun z=>rightR (M40Ordinary.psi:ℝ) (z.1+z.2) (z.1^2+z.2^2) s,
  by cases s <;> unfold rightR <;> fun_prop⟩

theorem L0_eval (a : Label) (m : ℕ) : L0 a m=(leftQ [] a m:ℝ) := by
  cases a <;> norm_num [L0,markR,ramp,leftQ,M40Mixed.unm,M40Mixed.oneMark,M40Mixed.twoMark,M40Mixed.trunc]

theorem R0_eval (s : Slot) : R0 s=(rightQ [] s:ℝ) := by
  cases s <;> norm_num [R0,rightQ,rightR]

def cutMonomial (p q m : ℕ) : C(ℝ×ℝ,ℝ) :=
  ⟨fun z=>(z.1^p*z.2^q)*ramp (m+1) (z.1+z.2),by have hc:=ramp_cont m; fun_prop⟩

theorem eval_cutMonomial (a b p q m : ℕ) (ha : a<80) (hb : b<80) :
    rectFunctional a b (cutMonomial p q m) = (M40Mixed.trunc [(a,p),(b,q)] (m+1):ℝ) := by
  rw [← physical_trunc_pair _ _ _ _ _ ha hb]
  change (∫ x in left a..right a, affine a x * ∫ y in left b..right b,
    affine b y*((x^p*y^q)*ramp (m+1) (x+y)))=_
  apply intervalIntegral.integral_congr; intro x _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro y _
  dsimp only [pairIntegrand]; ring

theorem L1_eval (a : ℕ) (l : Label) (m : ℕ) :
    cellFunctional a (L1 l m)=(leftQ [a] l m:ℝ) := by
  cases l with
  | empty => simpa [cellFunctional,L1,markR,leftQ,M40Mixed.unm,cell,vh] using eval_ramp a m
  | one r =>
    change (∫ x in left a..right a, affine a x*(x^(r+1)*ramp (m+1) x))=_
    simp_rw [← mul_assoc,physical_trunc_one]
    rfl
  | two u v => simp [cellFunctional,L1,markR,leftQ,M40Mixed.twoMark,cell,pow_add]

theorem L2_eval (a b : ℕ) (ha : a<80) (hb : b<80) (l : Label) (m : ℕ) :
    rectFunctional a b (L2 l m)=(leftQ [a,b] l m:ℝ) := by
  cases l with
  | empty =>
    have e : L2 .empty m = cutMonomial 0 0 m := by ext z; simp [L2,markR,cutMonomial]
    rw [e,eval_cutMonomial _ _ _ _ _ ha hb]; rfl
  | one p =>
    have e : L2 (.one p) m = cutMonomial (p+1) 0 m+cutMonomial 0 (p+1) m := by
      ext z; simp [L2,markR,cutMonomial]; ring
    rw [e,map_add,eval_cutMonomial _ _ _ _ _ ha hb,eval_cutMonomial _ _ _ _ _ ha hb]
    simp [leftQ,M40Mixed.oneMark]
  | two p q =>
    have e : L2 (.two p q) m = cutMonomial (p+1) (q+1) m+cutMonomial (q+1) (p+1) m := by
      ext z; simp [L2,markR,cutMonomial,pow_add]; ring
    rw [e,map_add,eval_cutMonomial _ _ _ _ _ ha hb,eval_cutMonomial _ _ _ _ _ ha hb]
    simp [leftQ,M40Mixed.twoMark]

theorem R1_eval (a : ℕ) (s : Slot) : cellFunctional a (R1 s)=(rightQ [a] s:ℝ) := by
  let ψ := (M40Ordinary.psi:ℝ)
  have E (p : ℕ) : cellFunctional a (vp p)=(M40Mixed.cm a p:ℝ) := eval_power a p
  cases s with
  | constant =>
    have e : R1 .constant=vp 0 := by ext x; simp [R1,rightR,vp]
    rw [e,E]; simp [rightQ]
  | first =>
    have e : R1 .first=vp 0-ψ • vp 1 := by ext x; simp [R1,rightR,vp,ψ,smul_eq_mul]
    rw [e,map_sub,map_smul,E,E]; simp [rightQ,ψ,smul_eq_mul]
  | second =>
    have e : R1 .second=(1/2:ℝ) • vp 0-ψ • vp 1-(ψ^2/2) • vp 2 := by
      ext x; simp [R1,rightR,vp,ψ,smul_eq_mul]; ring
    rw [e,map_sub,map_sub,map_smul,map_smul,map_smul,E,E,E]; simp [rightQ,ψ,smul_eq_mul]; ring

theorem R2_eval (a b : ℕ) (s : Slot) : rectFunctional a b (R2 s)=(rightQ [a,b] s:ℝ) := by
  let ψ := (M40Ordinary.psi:ℝ)
  let T := fun p q => tensor (vp p) (vp q)
  have E (p q : ℕ) : rectFunctional a b (T p q)=(M40Mixed.cm a p:ℝ)*(M40Mixed.cm b q:ℝ) := by
    simp only [T,eval_tensor,eval_power]
  cases s with
  | constant =>
    have e : R2 .constant=T 0 0 := by ext z; simp [R2,rightR,T,vp,tensor]
    rw [e,E]; simp [rightQ]
  | first =>
    have e : R2 .first=T 0 0-ψ • (T 1 0+T 0 1) := by ext z; simp [R2,rightR,T,vp,tensor,ψ,smul_eq_mul] <;> ring
    simp only [e,map_add,map_sub,map_smul,E]; simp [rightQ,ψ,smul_eq_mul]
  | second =>
    have e : R2 .second=(1/2:ℝ) • T 0 0-ψ • (T 1 0+T 0 1)+ψ^2 • (T 1 1-(1/2:ℝ) • (T 2 0+T 0 2)) := by
      ext z; simp [R2,rightR,T,vp,tensor,ψ,smul_eq_mul]; ring
    simp only [e,map_add,map_sub,map_smul,E]; simp [rightQ,ψ,smul_eq_mul]; ring

#print axioms L2_eval
#print axioms R2_eval
end FortyBoxPhysicalWords
end
