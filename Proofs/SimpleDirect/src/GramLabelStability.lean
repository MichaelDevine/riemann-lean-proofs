/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramHeightMarkTransfer

open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram
open FortyBoxMarked

def markProfile (l : Label) (y L : ℝ) (z H : ℕ → ℂ) : ℕ → ℂ :=
  match l with
  | .empty => H
  | .one r => heightMark y L r z H
  | .two r s => fun n => heightMark y L r z (heightMark y L s z H) n -
      heightMark y L (r+s+1) z H n

theorem cut_markProfile (l : Label) (y L : ℝ) (C F : ℕ → ℂ)
    (hC : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → C (a*b)=C a*C b) :
    cutSum y C (fun k => F k*(l.weight L k:ℂ)) =
      markProfile l y L (phaseCoeff C) (cutSum y C F) := by
  cases l with
  | empty => simp [Label.weight,markProfile]
  | one r => exact cut_one_mark y L r C F hC
  | two r s => exact funext (physical_cut_two y L r s C F hC)

theorem label_stability {y L D K B : ℝ} (hy : 1≤Real.log y) (hL : Real.log y≤L)
    (hD : 0≤D) (hK : 0≤K) (hB : 0≤B) (E : ℕ → ℝ) (H J z : ℕ → ℂ)
    (hE : ∀ m : ℕ, 0 < m → (m:ℝ)≤y → 0≤E m)
    (hA : ∀ r m : ℕ, 0 < m → (m:ℝ)≤y → freshAvg y L r m E ≤ D*E m)
    (hz : ∀ n p : ℕ, 0 < n → (n:ℝ)≤y → p ∈ freshPrimes y n → ‖z p‖≤B)
    (herr : ∀ m : ℕ, 0 < m → (m:ℝ)≤y → ‖H m-J m‖≤K*E m)
    (l : Label) (n : ℕ) (hn : 0 < n) (hny : (n:ℝ)≤y) :
    ‖markProfile l y L z H n - markProfile l y L z J n‖ ≤
      (K*((1+B*D)^2+(1+B*D)))*E n := by
  let c := 1+B*D
  have hc : 1≤c := le_add_of_nonneg_right (mul_nonneg hB hD)
  have hc0 : 0≤c := zero_le_one.trans hc
  have hEN := hE n hn hny
  have hk' : 0≤K*c := mul_nonneg hK hc0
  have one (r m : ℕ) (hm : 0 < m) (hm' : (m:ℝ)≤y) :
      ‖heightMark y L r z H m-heightMark y L r z J m‖ ≤ (K*c)*E m :=
    heightMark_error hy hL hD hK hB E H J z r hE (hA r) hz herr m hm hm'
  have hmul : K*c≤K*(c^2+c) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg c)) hK
  cases l with
  | empty =>
    exact (herr n hn hny).trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right hK hc).trans hmul) hEN)
  | one r => exact (one r n hn hny).trans (mul_le_mul_of_nonneg_right hmul hEN)
  | two r s =>
    have htwo := heightMark_error hy hL hD hk' hB E (heightMark y L s z H)
      (heightMark y L s z J) z r hE (hA r) hz (one s) n hn hny
    let A := heightMark y L r z (heightMark y L s z H) n
    let A' := heightMark y L r z (heightMark y L s z J) n
    let B₁ := heightMark y L (r+s+1) z H n
    let B₂ := heightMark y L (r+s+1) z J n
    change ‖(A-B₁)-(A'-B₂)‖ ≤ K*(c^2+c)*E n
    rw [show (A-B₁)-(A'-B₂) = (A-A')-(B₁-B₂) by ring]
    calc _ ≤ ‖A-A'‖+‖B₁-B₂‖ := norm_sub_le _ _
         _ ≤ ((K*c)*c)*E n + (K*c)*E n := add_le_add htwo (one (r+s+1) n hn hny)
         _ = _ := by ring

end FortyBoxGram
end
