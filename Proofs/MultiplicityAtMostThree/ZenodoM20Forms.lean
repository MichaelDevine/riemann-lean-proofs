-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ZenodoM20Data

namespace ZenodoM20

def theta : ℚ := 49999/100000
def h : ℚ := 9999/10000
def a : ℚ := 4074498144/10^15
def b : ℚ := 1000223778830/10^12
def lambda : ℚ := 505377504/10^9
def E : ℚ := 26837334427014948649038901843807861496789665275722093933 /
  10260399302372571263460183708057600000000000000000000000000
def rate : ℚ := (b-E)/(b-a)
def floorRate : ℚ := 99738902533331551278 / 10^20

def realEntry (i j : Nat) : ℚ :=
  (((realTriangle[min i j]?.getD #[])[max i j - min i j]?.getD 0 : Int) : ℚ) / 100000000

/-- Imaginary indices 0..11 are derivative coordinates, 12..31 are bins.
Only strict-band bin pairs have independent imaginary coefficients. -/
def imagEntry (i j : Nat) : ℚ :=
  let u := min i j
  let v := max i j
  if 12 ≤ u ∧ (u-12)+(v-12)+2 ≤ 20 then
    (((imagOverrides[u-12]?.getD #[])[v-u]?.getD 0 : Int) : ℚ) / 100000000
  else realEntry (i+1) (j+1)

def realQ (i j : Fin 33) := realEntry i.val j.val
def imagQ (i j : Fin 32) := imagEntry i.val j.val
def globalR (i j : Fin 33) : ℚ :=
  realQ i j - (if i = 0 ∧ j = 0 then a else 0)

def restrictIndex (i : Fin 21) : Fin 33 :=
  ⟨if i.val = 0 then 0 else 12+i.val, by split <;> omega⟩

def localR (i j : Fin 21) : ℚ :=
  realQ (restrictIndex i) (restrictIndex j)
    - (if i = 0 ∧ j = 0 then b+lambda*(1/h-4) else 0)
    + (if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then lambda else 0)

theorem real_symmetric (i j : Fin 33) : realQ i j = realQ j i := by
  simp only [realQ, realEntry, min_comm j.val i.val, max_comm j.val i.val]

theorem imag_symmetric (i j : Fin 32) : imagQ i j = imagQ j i := by
  simp only [imagQ, imagEntry, realEntry, min_comm j.val i.val, max_comm j.val i.val,
    min_comm (j.val+1) (i.val+1), max_comm (j.val+1) (i.val+1)]

/-- These include all derivative-touching entries, and all bin pairs whose
upper endpoint sum is not strictly below one. The natural-number version
uses the exact witness h=9999/10000. -/
theorem forward_cancel (i j : Fin 32)
    (hout : i.val < 12 ∨ j.val < 12 ∨ 20 < (i.val-12)+(j.val-12)+2) :
    imagQ i j = realQ i.succ j.succ := by
  have hc : ¬(12 ≤ min i.val j.val ∧
      (min i.val j.val - 12)+(max i.val j.val - 12)+2 ≤ 20) := by
    rintro ⟨hu, hv⟩
    rcases hout with h | h | h <;> omega
  unfold imagQ imagEntry realQ
  dsimp only
  split
  · exact False.elim (hc (by assumption))
  · rfl

theorem independent_pairs_strict (i j : Fin 20)
    (hin : i.val+j.val+2 ≤ 20) :
    ((i.val+j.val+2 : Nat) : ℚ)*h/20 < 1 := by
  have hc : ((i.val+j.val+2 : Nat) : ℚ) ≤ 20 := by exact_mod_cast hin
  unfold h
  linarith

theorem constants_valid : 0 < lambda ∧ a < b ∧ floorRate ≤ rate := by
  decide +kernel

/-- Real quadratic form of a rational coefficient matrix. -/
noncomputable def quad {n : Nat} (A : Fin n → Fin n → ℚ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j : ℝ)*x i*x j

def Nonneg {n : Nat} (A : Fin n → Fin n → ℚ) : Prop :=
  ∀ x, 0 ≤ quad A x

end ZenodoM20
