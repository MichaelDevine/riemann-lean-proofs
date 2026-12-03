/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramCoprimeInverse
import GramLabelStability
import GramPhysicalTransfer

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram
open FortyBoxMarked

theorem heightMark_congr {y L : ℝ} {H G z : ℕ → ℂ} (r : ℕ)
    (h : ∀ m : ℕ, 0 < m → (m:ℝ)≤y → H m=G m) (n : ℕ) (hn : 0 < n) (hny : (n:ℝ)≤y) :
    heightMark y L r z H n = heightMark y L r z G n := by
  unfold heightMark
  rw [h n hn hny]
  congr 1
  exact Finset.sum_congr rfl fun p hp => congrArg _ (h (n*p)
    (reached_modulus hn hny hp).1 (reached_modulus hn hny hp).2)

theorem markProfile_congr {y L : ℝ} (l : Label) {H G z : ℕ → ℂ}
    (h : ∀ m : ℕ, 0 < m → (m:ℝ)≤y → H m=G m) (n : ℕ) (hn : 0 < n) (hny : (n:ℝ)≤y) :
    markProfile l y L z H n = markProfile l y L z G n := by
  cases l with
  | empty => exact h n hn hny
  | one r => exact heightMark_congr r h n hn hny
  | two r s =>
    change heightMark y L r z (heightMark y L s z H) n - heightMark y L (r+s+1) z H n =
      heightMark y L r z (heightMark y L s z G) n - heightMark y L (r+s+1) z G n
    rw [heightMark_congr (L:=L) (z:=z) r (heightMark_congr (L:=L) (z:=z) s h) n hn hny,
      heightMark_congr (z:=z) (r+s+1) h n hn hny]

/-- The *comparison profile itself* admits the same finite tuple
placement formula as the true coprime arithmetic sums. Surjectivity of
the finite Möbius transform proves this without a second two-prime
case analysis. The fresh-modulus cut is essential at a linear taper. -/
theorem profile_placements (l : Label) (y L : ℝ) (C H : ℕ → ℂ) (h1 : C 1=1)
    (hC : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → C (a*b)=C a*C b)
    (n : ℕ) (hn : 0 < n) (hny : (n:ℝ)≤y) :
    let J := markSet l ⌊y⌋₊
    let P := markProduct l
    let u := fun i => (markWt l L i:ℂ)
    markProfile l y L (phaseCoeff C) H n = ∑ i ∈ J, let R := freshPart (P i) n
      u i*(((μ R:ℂ)*C R)*(if n*R≤⌊y⌋₊ then H (n*R) else 0)) := by
  let N := ⌊y⌋₊
  let J := markSet l N
  let P := markProduct l
  let u := fun i => (markWt l L i:ℂ)
  obtain ⟨F,hF⟩ := coprime_transform_surjective N C H h1
  have hy0 : 0≤y := (Nat.cast_nonneg n).trans hny
  have hc (m : ℕ) (hm : 0 < m) : coprimeSum (N/m) m C F = if m≤N then H m else 0 := by
    by_cases hm' : m≤N
    · rw [if_pos hm']; exact hF m hm hm'
    · rw [if_neg hm',Nat.div_eq_of_lt (lt_of_not_ge hm')]
      simp [coprimeSum]
  have hHg (m : ℕ) (hm : 0 < m) (hmy : (m:ℝ)≤y) : H m = cutSum y C F m := by
    unfold cutSum
    rw [Nat.floor_div_natCast]
    exact (hF m hm (Nat.le_floor hmy)).symm
  change markProfile l y L (phaseCoeff C) H n =
    ∑ i ∈ J, let R := freshPart (P i) n; u i*(((μ R:ℂ)*C R)*(if n*R≤N then H (n*R) else 0))
  rw [markProfile_congr l hHg n hn hny,←cut_markProfile l y L C F hC]
  have hmarks (k : ℕ) (hk : 0 < k) (hN : k≤N) :
      (l.weight L k:ℂ) = ∑ i ∈ J, if P i∣k then u i else 0 := by
    rw [←marks_exact l L hk hN]
    unfold divisorMark
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((if P i∣k then markWt l L i else 0:ℝ):ℂ) =
      (if P i∣k then (markWt l L i:ℂ) else 0)
    by_cases hd : P i∣k <;> simp [hd]
  have hsum : cutSum y C (fun k => F k*(l.weight L k:ℂ)) n =
      ∑ a ∈ (Finset.Icc 1 (N/n)).filter (fun a => Nat.Coprime a n),
        (μ a:ℂ)*C a*F (n*a) * ∑ i ∈ J, if P i∣n*a then u i else 0 := by
    unfold cutSum coprimeSum
    rw [Nat.floor_div_natCast]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hk : n*a≤N := (Nat.mul_le_mul_left n hmem.2).trans (Nat.mul_div_le _ _)
    dsimp only
    rw [hmarks (n*a) (Nat.mul_pos hn hmem.1) hk]
    ring
  rw [hsum,tuple_peel J P u (markProduct_sq l N) (N/n) n C F hC]
  refine Finset.sum_congr rfl fun i hi => ?_
  let R := freshPart (P i) n
  have hr := (freshPart_facts (n:=n) (markProduct_sq l N i hi)).1
  change u i*(((μ R:ℂ)*C R)*coprimeSum (N/n/R) (n*R) C F) = _
  rw [Nat.div_div_eq_div_mul,hc (n*R) (Nat.mul_pos hn hr)]

end FortyBoxGram
end
