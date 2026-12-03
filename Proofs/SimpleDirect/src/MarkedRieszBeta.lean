/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Exact finite partial fractions for the unmarked side of a marked Gram term.
-/
import MarkedRieszFractions
import MarkedGramKernel

namespace FortyBoxMarkedRiesz
open FortyBoxGram

def shiftRun (m : ℚ) (offset len : ℕ) : ℚ :=
  ((List.range len).map fun i => m + ((offset+i:ℕ):ℚ)).prod

theorem run_factorial (n offset len : ℕ) :
    (((n+offset+len).factorial:ℕ):ℚ) =
      ((n+offset).factorial:ℚ) * shiftRun (n+1) offset len := by
  induction len with
  | zero => simp [shiftRun]
  | succ l ih =>
    rw [show n+offset+(l+1)=(n+offset+l)+1 by omega, Nat.factorial_succ]
    push_cast
    rw [ih]
    simp [shiftRun,List.range_succ] <;> ring

def poles (h k c : ℕ) : List ℕ :=
  List.range h ++ (List.range c).map (fun i => h+k+i)

theorem poles_nodup (h k c : ℕ) : (poles h k c).Nodup := by
  apply List.Nodup.append List.nodup_range
  · exact List.Nodup.map (f := fun i : ℕ => h+k+i) (by
      intro i j hij
      change h+k+i=h+k+j at hij
      exact Nat.add_left_cancel hij) List.nodup_range
  · intro x hx hy
    have hx' := List.mem_range.mp hx
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hy
    omega

theorem poles_prod (m : ℚ) (h k c : ℕ) :
    ((poles h k c).map fun (s : ℕ) => m+(s:ℚ)).prod =
    shiftRun m 0 h * shiftRun m (h+k) c := by
  simp [poles,shiftRun,List.map_map,Function.comp_def]

/-- Write the left Mellin exponent as a=1-h and the right as b=j-k.
The two consecutive blocks 0,...,h-1 and h+k,...,h+k+c-1 are disjoint. -/
theorem beta_split (n j h k c : ℕ) (θ : ℚ) :
    betaValue (n+1) j (1-(h:ℤ)) ((j:ℤ)-k) c θ =
      ((n+1:ℕ):ℚ)*((j.factorial:ℚ)/(k.factorial:ℚ)) *
      θ^((c:ℤ)-(1-(h:ℤ))-((j:ℤ)-k)) /
      ((poles h k c).map fun (s : ℕ) => ((n+1:ℕ):ℚ)+(s:ℚ)).prod := by
  have hx : ((n+1:ℕ):ℤ)-(1-(h:ℤ)) = ((n+h:ℕ):ℤ) := by push_cast; ring
  have hy : (j:ℤ)-((j:ℤ)-k) = (k:ℤ) := by ring
  unfold betaValue
  rw [hx,hy]
  simp only [Int.natCast_nonneg,not_lt.mpr (Int.natCast_nonneg _), or_self,if_false,
    Int.toNat_natCast]
  rw [poles_prod]
  have hA := run_factorial n 0 h
  have hB : ((n+h+k+c).factorial:ℚ) = ((n+h+k).factorial:ℚ)*shiftRun (n+1) (h+k) c := by
    simpa only [Nat.add_assoc] using run_factorial n (h+k) c
  simp only [Nat.add_zero] at hA
  have rA : shiftRun (n+1) 0 h ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hA
    exact (by positivity : (((n+h).factorial:ℕ):ℚ) ≠ 0) hA
  have rB : shiftRun (n+1) (h+k) c ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hB
    exact (by positivity : (((n+h+k+c).factorial:ℕ):ℚ) ≠ 0) hB
  rw [Nat.factorial_succ n]
  push_cast
  rw [hB,hA]
  field_simp [rA,rB,Nat.factorial_ne_zero] <;> ring

theorem beta_representative (j h k c : ℕ) (θ : ℚ) (hne : poles h k c ≠ []) :
    ∃ l : Coefficients, (∀ a ∈ l, a.1 ∈ poles h k c) ∧ ∀ n : ℕ,
      betaValue (n+1) j (1-(h:ℤ)) ((j:ℤ)-k) c θ =
        ((n+1:ℕ):ℚ)*((j.factorial:ℚ)/(k.factorial:ℚ)) *
        θ^((c:ℤ)-(1-(h:ℤ))-((j:ℤ)-k)) * response ((n+1:ℕ):ℚ) l := by
  obtain ⟨l,hs,hr⟩ := representation (poles h k c) hne (poles_nodup h k c)
  refine ⟨l,hs,fun n => ?_⟩
  rw [beta_split,hr _ (by positivity)]
  ring

end FortyBoxMarkedRiesz
