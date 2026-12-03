/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
All empty, one- and two-letter Riesz rows of the forty-box table.
-/
import ClippedCorners

namespace FortyBoxSpline
open M40Mixed M40Ordinary

/-- A linear functional on a raw clipped power, indexed by knot and degree. -/
abbrev KnotFunctional := Nat → Nat → ℚ

def onMonomial (j : ℕ) : KnotFunctional :=
  fun cut degree => ((j+1 : ℕ):ℚ) * betaQ ((cut:ℚ)/20) j degree

abbrev Corner := Nat → Nat → Nat → Nat → ℚ

def applyCorner (F : KnotFunctional) (q : Nat) : Corner :=
  fun d i k cut => cornerCoeff d i k q * F cut (i+k+d+q)

def oneR (B : Corner) (c p h : Nat) : ℚ :=
  ((List.range (p+2)).map (fun i => mono c p h i * B 1 i 0 (20-(c/2+h)))).sum

def twoR (B : Corner) (c p e q h l : Nat) : ℚ :=
  ((List.range (p+2)).map (fun i => ((List.range (q+2)).map (fun k =>
    mono c p h i * mono e q l k * B 2 i k (20-(c/2+e/2+h+l)))).sum)).sum

def cutResponse (F : KnotFunctional) (ls : List Letter) (q : ℕ) : ℚ :=
  let B := applyCorner F q
  match ls with
  | [] => F 20 q
  | [(c,p)] => oneR B c p 0 - oneR B c p 1
  | [(c,p),(e,r)] => twoR B c p e r 0 0 - twoR B c p e r 1 0 -
      twoR B c p e r 0 1 + twoR B c p e r 1 1
  | _ => 0

private theorem sum_scaled {α : Type*} (l : List α) (f g : α → ℚ) (c : ℚ)
    (h : ∀ x, f x=c*g x) : (l.map f).sum = c*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [h, ih, mul_add]

def correction (j q : ℕ) : ℚ := fact (j+1) * fact q / fact (j+1+q)

theorem eval_corner (j q d i k cut : ℕ) :
    applyCorner (onMonomial j) q d i k cut =
      correction j q * simplex d i k (j+1+q) cut := by
  simpa [applyCorner,onMonomial,correction,mul_assoc] using corner_response d i k q j cut

private theorem eval_one (j q c p h : ℕ) :
    oneR (applyCorner (onMonomial j) q) c p h = correction j q * oneCorner c p (j+1+q) h := by
  unfold oneR oneCorner
  apply sum_scaled
  intro i
  rw [eval_corner]
  ring

private theorem eval_two (j q c p e r h l : ℕ) :
    twoR (applyCorner (onMonomial j) q) c p e r h l =
      correction j q * twoCorner c p e r (j+1+q) h l := by
  unfold twoR twoCorner
  apply sum_scaled
  intro i
  apply sum_scaled
  intro k
  rw [eval_corner]
  ring

private theorem eval_empty (j q : ℕ) : onMonomial j 20 q = correction j q := by
  unfold onMonomial betaQ correction fact
  have h₁ : ((20:ℕ):ℚ)/20 = 1 := by norm_num
  rw [h₁,one_pow,Nat.factorial_succ j,show j+q+1=j+1+q by omega]
  push_cast
  ring

theorem cut_response_monomial (ls : List Letter) (q j : ℕ) :
    cutResponse (onMonomial j) ls q = correction j q * M40Mixed.trunc ls (j+1+q) := by
  rcases ls with _ | ⟨⟨c,p⟩,ls⟩
  · simpa [cutResponse,M40Mixed.trunc] using eval_empty j q
  rcases ls with _ | ⟨⟨e,r⟩,ls⟩
  · simp only [cutResponse,M40Mixed.trunc,eval_one]
    ring
  rcases ls with _ | ⟨x,xs⟩
  · simp only [cutResponse,M40Mixed.trunc,eval_two]
    ring
  · simp [cutResponse,M40Mixed.trunc]

/-- The linear image of the raw knot coefficients before removing global polynomials.
The empty, one- and two-label convolutions are the same as in the reflected table. -/
def partResponse (F : KnotFunctional) (l r : List Nat) : ℚ :=
  let weight (k : Nat) := (r.map (fun c => cm c k)).prod
  let linear (k : Nat) := match r with
    | [] => 0
    | [a] => cm a k
    | [a,b] => cm a k * cm b 0 + cm a 0 * cm b k
    | _ => 0
  let pair := if r.length=2 then weight 1 else 0
  let unit := weight 0
  let f := unit/2 - psi * linear 1 + psi^2 * (pair-linear 2/2)
  let v := unit-psi*linear 1
  let ls := l.map (fun c => (c,0))
  f*cutResponse F ls 0 + v*θ*cutResponse F ls 1

theorem part_response_monomial (j : ℕ) (l r : List Nat) :
    partResponse (onMonomial j) l r = part l r [] (j+1) := by
  rcases r with _ | ⟨a,r⟩
  all_goals try (rcases r with _ | ⟨b,r⟩)
  all_goals try (rcases r with _ | ⟨c,r⟩)
  all_goals
    unfold partResponse part unm
    simp only [cut_response_monomial,correction,correction_zero,correction_one,add_zero,one_mul]
    push_cast
    ring

def wordResponse (F : KnotFunctional) : Word → ℚ
  | .empty => partResponse F [] []
  | .one a => partResponse F [] [a] - partResponse F [a] []
  | .two a b => partResponse F [] [a,b] - partResponse F [a] [b] -
      partResponse F [b] [a] + partResponse F [a,b] []

/-- The Riesz knot construction agrees, coefficientwise at every degree,
with the unmarked row in the physical reflected-moment table. -/
theorem word_response_monomial (w : Word) (j : ℕ) :
    wordResponse (onMonomial j) w = mixed [] (j+1) w := by
  cases w <;> simp only [wordResponse, mixed, part_response_monomial]

end FortyBoxSpline
