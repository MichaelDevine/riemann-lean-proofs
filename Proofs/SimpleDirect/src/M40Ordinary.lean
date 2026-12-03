/-
Michael Devine
mike@circumjovial.com
https://circumjovial.com
-/
import Mathlib

namespace M40Ordinary

set_option maxRecDepth 65536
set_option maxHeartbeats 0

inductive Word
  | empty
  | one (a : Nat)
  | two (a b : Nat)
deriving DecidableEq, Repr

def words : List Word :=
  [Word.empty] ++ (List.range 80).map Word.one ++
    (List.range 80).flatMap (fun a =>
      ((List.range (80-a)).filter (fun i => decide (a/2 + (a+i)/2 + 2 ≤ 40))).map
        (fun i => Word.two a (a+i)))

/-- Integral of (b+x)x^j on the unit interval. -/
def moment (b j : Nat) : ℚ := (b:ℚ) / ((j:ℚ)+1) + 1 / ((j:ℚ)+2)

def center (b : Nat) : ℚ := (3*(b:ℚ)+2) / (3*(2*(b:ℚ)+1))

def norm (c : Nat) : ℚ :=
  let b := c/2
  let a := center b
  if c%2 = 0 then moment b 0 / 1600
  else (moment b 2 - 2*a*moment b 1 + a^2*moment b 0) / 1600

def deletionMoment (c : Nat) : ℚ :=
  let b := c/2
  if c%2=0 then moment b 0 / 1600
  else (moment b 1-center b*moment b 0) / 1600

theorem centered (b : Nat) : moment b 1 - center b * moment b 0 = 0 := by
  have h : (3:ℚ)*(2*(b:ℚ)+1) ≠ 0 := by positivity
  unfold moment center
  norm_num only [Nat.cast_zero, Nat.cast_one]
  field_simp [h]
  <;> ring

def diagonal : Word → ℚ
  | .empty => 1
  | .one a => norm a
  | .two a b => (if a=b then 2 else 1) * norm a * norm b

def psi : ℚ := 999999999999 / 1000000000000

def drops : Word → Word → ℚ
  | .one a, .empty => -psi * deletionMoment a
  | .two a b, .one c =>
      -psi * norm c *
        ((if b=c then deletionMoment a else 0) + (if a=c then deletionMoment b else 0))
  | _, _ => 0

def ordinary (u v : Word) : ℚ :=
  if u=v then diagonal u else drops u v + drops v u

theorem symmetric (u v : Word) : ordinary u v = ordinary v u := by
  by_cases h : u=v
  · subst v
    rfl
  · simp [ordinary, h, Ne.symm h, add_comm]

example : words.length = 1661 := by decide
theorem norm_bounds {c : Nat} (hc : c < 80) : 0 < norm c ∧ norm c < (1/40:ℚ) := by
  interval_cases c <;> norm_num [norm, moment, center]
example : ordinary (.two 0 0) (.one 0) = -psi/(2*1600^2) := by
  norm_num [ordinary, drops, norm, deletionMoment, moment, psi]

end M40Ordinary
