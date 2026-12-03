/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalTransfer

open scoped BigOperators
noncomputable section
open Classical
namespace FortyBoxGram
open FortyBoxMarked

abbrev arity : Label → ℕ
  | .empty => 0
  | .one _ => 1
  | .two _ _ => 2

def degrees : (l : Label) → Fin (arity l) → ℕ
  | .empty => Fin.elim0
  | .one r => fun _ => r
  | .two r s => ![r,s]

def admissible : (l : Label) → MarkIdx l → Prop
  | .empty,_ => True
  | .one _,_ => True
  | .two _ _,z => z.1≠z.2

abbrev Raw (l : Label) (N : ℕ) :=
  {u : MarkIdx l // u ∈ markSet l N ∧ admissible l u}
abbrev PrimeBox (N : ℕ) := {p : ℕ // p ∈ primeBox N}

def toTuple : ∀ (l : Label) (N : ℕ), Raw l N → (Fin (arity l) ↪ PrimeBox N)
  | .empty,_,_ => ⟨Fin.elim0,by intro a; exact a.elim0⟩
  | .one _,_,u => ⟨fun _ => ⟨u.1,u.2.1⟩,fun a b _ => (Subsingleton.elim a b : (a:Fin 1)=b)⟩
  | .two _ _,_,u => by
      let p : PrimeBox _ := ⟨u.1.1,(Finset.mem_product.mp u.2.1).1⟩
      let q : PrimeBox _ := ⟨u.1.2,(Finset.mem_product.mp u.2.1).2⟩
      have h : p≠q := fun he => u.2.2 (congrArg Subtype.val he)
      have inj : Function.Injective (![p,q] : Fin 2 → PrimeBox _) := by
        intro i j he
        fin_cases i <;> fin_cases j
        · rfl
        · exact (h (show p=q from he)).elim
        · exact (h (show q=p from he).symm).elim
        · rfl
      exact ⟨![p,q],inj⟩

def fromTuple : ∀ (l : Label) (N : ℕ), (Fin (arity l) ↪ PrimeBox N) → Raw l N
  | .empty,_,_ => ⟨(),Finset.mem_singleton_self (),True.intro⟩
  | .one _,_,a => ⟨(a 0).1,(a 0).2,True.intro⟩
  | .two _ _,_,a => ⟨((a 0).1,(a 1).1),Finset.mem_product.mpr ⟨(a 0).2,(a 1).2⟩,
      fun he => (by decide : (0:Fin 2)≠1) (a.injective (Subtype.ext he))⟩

def coordinateEquiv (l : Label) (N : ℕ) : Raw l N ≃ (Fin (arity l) ↪ PrimeBox N) where
  toFun := toTuple l N
  invFun := fromTuple l N
  left_inv := by
    intro x
    apply Subtype.ext
    cases l with
    | empty => exact (@Subsingleton.elim Unit _ _ _)
    | one _ => rfl
    | two _ _ => rfl
  right_inv := by
    intro a
    ext i
    cases l with
    | empty => exact i.elim0
    | one _ => fin_cases i; rfl
    | two _ _ => fin_cases i <;> rfl

theorem tuple_product (l : Label) (N : ℕ) (a : Fin (arity l) ↪ PrimeBox N) :
    markProduct l (fromTuple l N a).1 = ∏ i, (a i).1 := by
  cases l with
  | empty => change 1 = ∏ i : Fin 0, (a i).1; simp
  | one r =>
    change (a 0).1 = ∏ i : Fin 1, (a i).1
    simp
  | two r s =>
    change (a 0).1.lcm (a 1).1 = ∏ i : Fin 2, (a i).1
    rw [Fin.prod_univ_two]
    have h₀ : (a 0).1.Prime := (Finset.mem_filter.mp (a 0).2).2
    have h₁ : (a 1).1.Prime := (Finset.mem_filter.mp (a 1).2).2
    have h : (a 0).1 ≠ (a 1).1 := fun he => (by decide : (0:Fin 2)≠1) (a.injective (Subtype.ext he))
    exact ((Nat.coprime_primes h₀ h₁).mpr h).lcm_eq_mul

theorem tuple_weight (l : Label) (N : ℕ) (L : ℝ) (a : Fin (arity l) ↪ PrimeBox N) :
    markWt l L (fromTuple l N a).1 = ∏ i, (xp L (a i).1)^(degrees l i+1) := by
  cases l with
  | empty => change 1 = ∏ i : Fin 0, (xp L (a i).1)^(degrees .empty i+1); simp
  | one r =>
    change (xp L (a 0).1)^(r+1) = ∏ i : Fin 1, (xp L (a i).1)^(r+1)
    simp
  | two r s =>
    have h : (a 0).1 ≠ (a 1).1 := fun he => (by decide : (0:Fin 2)≠1) (a.injective (Subtype.ext he))
    change (if (a 0).1=(a 1).1 then 0 else _) =
      ∏ i : Fin 2, (xp L (a i).1)^(![r,s] i+1)
    rw [if_neg h,Fin.prod_univ_two]
    rfl

end FortyBoxGram
end
