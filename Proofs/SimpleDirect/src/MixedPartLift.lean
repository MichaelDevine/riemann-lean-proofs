/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   One linear expression for all native shared/complement reflected integrals. -/
import MixedExternalForms

noncomputable section
open Polynomial
namespace FortyBoxMarked.Mixed

inductive Slot | constant | first | second

def listOfLabel : Label → List ℕ
  | .empty => []
  | .one a => [a]
  | .two a b => [a,b]

def coeff2 (a b n : ℕ) : ℝ :=
  (M40Mixed.fact (a+1)*M40Mixed.fact (b+1)/M40Mixed.fact (a+b+3)*M40Mixed.freeBeta (a+b+3) (n+1):ℚ)

def assemble {E : Type*} [AddCommGroup E] [Module ℝ E] (l : Label) (n : ℕ)
    (B : Slot → Label → ℕ → E) : E :=
  let ψ := (M40Ordinary.psi:ℝ)
  let θ := (M40Mixed.θ:ℝ)
  let j := n+1
  let com (u : Label) := B .second u n+(θ/((j:ℝ)+1)) • B .first u (n+1)
  let free (a : ℕ) (u : Label) := (M40Mixed.freeBeta (a+1) j:ℝ) • B .first u (a+n+2) -
    ( (a:ℝ)/(2*((a:ℝ)+2))*(M40Mixed.freeBeta (a+2) j:ℝ)) • B .constant u (a+n+3)
  match l with
  | .empty => com .empty
  | .one a => ψ^(a+1) • com (.one a)+free a .empty
  | .two a b => ψ^(a+b+2) • com (.two a b) + ψ^(a+1) • free b (.one a) +
       ψ^(b+1) • free a (.one b) + coeff2 a b n • B .constant .empty (a+b+n+4)

theorem map_assemble {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (F : E→ₗ[ℝ] V) (l : Label) (n : ℕ) (B : Slot → Label → ℕ → E) :
    F (assemble l n B) = assemble l n (fun k a p => F (B k a p)) := by
  cases l <;> simp [assemble]

def rightQ (r : List ℕ) (s : Slot) : ℚ :=
  let ψ := M40Ordinary.psi
  let weight (k : ℕ) := (r.map (fun c=>M40Mixed.cm c k)).prod
  let linear (k : ℕ) := match r with
    | [] => 0
    | [a] => M40Mixed.cm a k
    | [a,b] => M40Mixed.cm a k*M40Mixed.cm b 0+M40Mixed.cm a 0*M40Mixed.cm b k
    | _ => 0
  match s with
  | .constant => weight 0
  | .first => weight 0-ψ*linear 1
  | .second => weight 0/2-ψ*linear 1+ψ^2*((if r.length=2 then weight 1 else 0)-linear 2/2)
def leftQ (l : List ℕ) (u : Label) (m : ℕ) : ℚ :=
  match u with
  | .empty => M40Mixed.unm l (m+1)
  | .one a => M40Mixed.oneMark l (m+1) a
  | .two a b => M40Mixed.twoMark l (m+1) a b

theorem assemble_table (l r : List ℕ) (u : Label) (n : ℕ) (hr : r.length ≤ 2) :
    assemble u n (fun s a m => ((rightQ r s:ℝ)*(leftQ l a m:ℝ))) =
      (M40Mixed.part l r (listOfLabel u) (n+1):ℝ) := by
  obtain rfl | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ : r=[] ∨ (∃ a,r=[a]) ∨ (∃ a b,r=[a,b]) := by
    cases r with
    | nil => exact Or.inl rfl
    | cons a r =>
      cases r with
      | nil => exact Or.inr (Or.inl ⟨a,rfl⟩)
      | cons b r =>
        cases r with
        | nil => exact Or.inr (Or.inr ⟨a,b,rfl⟩)
        | cons c r => simp at hr
  all_goals cases u <;> simp [assemble,M40Mixed.part,smul_eq_mul,leftQ,rightQ,listOfLabel,coeff2] <;>
    ring_nf <;> simp <;> ring

def rightR (ψ v z : ℝ) : Slot → ℝ
  | .constant => 1
  | .first => 1-ψ*v
  | .second => (1-ψ*v)^2/2-ψ^2*z
def markR (H : ℕ→ℝ) : Label → ℝ
  | .empty => 1
  | .one a => H (a+1)
  | .two a b => H (a+1)*H (b+1)-H ((a+1)+(b+1))

theorem fb_zero (n : ℕ) : (M40Mixed.freeBeta 0 (n+1):ℝ) = (M40Mixed.θ:ℝ)/((n+1:ℕ)+1:ℝ) := by
  simp [M40Mixed.freeBeta,M40Mixed.fact,Nat.factorial_succ]
  field_simp [Nat.factorial_ne_zero] <;> ring

theorem native_cutoff (m : ℕ) (t : ℝ) :
    cutoffPower (M40Mixed.θ:ℝ) ((M40Ordinary.psi:ℝ)*t) m = FortyBoxPhysicalWords.ramp m t := by
  have hψ : 0<(M40Ordinary.psi:ℝ) := by norm_num [M40Ordinary.psi]
  have half : (M40Mixed.θ:ℝ)=(M40Ordinary.psi:ℝ)/2 := by simp [M40Mixed.θ]
  have cond : (M40Ordinary.psi:ℝ)*t≤(M40Mixed.θ:ℝ) ↔ t≤1/2 := by rw [half]; constructor <;> intro h <;> nlinarith
  have hdiv : (M40Ordinary.psi:ℝ)*t/(M40Mixed.θ:ℝ)=2*t := by rw [half]; field_simp
  simp only [cutoffPower,FortyBoxPhysicalWords.ramp,cond,hdiv]

/-- H contains the shared *relative* powers, with s its first sum. v and z
are the complementary first and second relative sums. -/
theorem subset_assemble (l : Label) (n : ℕ) (H : ℕ→ℝ) (s v z : ℝ) (hs : 0 ≤ s) :
    let ψ := (M40Ordinary.psi:ℝ)
    subsetValue l (fun p=>ψ^p*H p) n (ψ*s) (ψ*v) (ψ^2*z) =
      assemble l n (fun k a m=>rightR ψ v z k * (markR H a * FortyBoxPhysicalWords.ramp (m+1) s)) := by
  dsimp only
  have hψ : 0<(M40Ordinary.psi:ℝ) := by norm_num [M40Ordinary.psi]
  have half : (M40Mixed.θ:ℝ)=(M40Ordinary.psi:ℝ)/2 := by simp [M40Mixed.θ]
  have hc : Distinct67.WPD.MMAux.Pc (X^(n+1)) (M40Mixed.θ:ℝ) ((M40Ordinary.psi:ℝ)*s)=FortyBoxPhysicalWords.ramp (n+1) s := by
    rw [half]; exact FortyBoxPhysicalWords.Pc_native n hψ hs
  have beta (a b : ℕ) : FortyBoxMixedMoments.betaCoef (a+1) (b+1) =
      (M40Mixed.fact (a+1)*M40Mixed.fact (b+1)/M40Mixed.fact (a+b+3):ℝ) := by
    simp [FortyBoxMixedMoments.betaCoef,M40Mixed.fact,show a+1+(b+1)+1=a+b+3 by omega]
  cases l <;> simp [subsetValue,allocations,Fin.sum_univ_succ,computedFree,nativeFree,native_cutoff,hc,fb_zero,
    assemble,rightR,markR,smul_eq_mul,coeff2,beta] <;> ring_nf <;> simp

#print axioms subset_assemble
end FortyBoxMarked.Mixed
end
