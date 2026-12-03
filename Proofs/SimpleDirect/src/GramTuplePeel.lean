/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramFreePrimePeel

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram

def freshPart (P n : ℕ) : ℕ := P/(P.gcd n)

/-- For squarefree P the unshared factor is coprime to n, even when the
prime factors of n have arbitrary exponents. -/
theorem freshPart_facts {P n : ℕ} (hs : Squarefree P) :
    0 < freshPart P n ∧ Nat.Coprime (freshPart P n) n ∧
      ∀ a : ℕ, P ∣ n*a ↔ freshPart P n ∣ a := by
  let D := P.gcd n
  let R := freshPart P n
  let m := n/D
  have hD : 0 < D := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hs.ne_zero)
  have hgP : D*R=P := Nat.mul_div_cancel' (Nat.gcd_dvd_left P n)
  have hgn : D*m=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right P n)
  have hRm : Nat.Coprime R m := Nat.coprime_div_gcd_div_gcd hD
  have hs' : Squarefree (D*R) := by rwa [hgP]
  have hDR : Nat.Coprime D R := Nat.coprime_of_squarefree_mul hs'
  have hR : 0 < R := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hs.ne_zero (by rw [← hgP,h,mul_zero])
  refine ⟨hR, ?_, ?_⟩
  · change Nat.Coprime R n
    rw [← hgn, Nat.coprime_mul_iff_right]
    exact ⟨hDR.symm,hRm⟩
  intro a
  change P ∣ n*a ↔ R ∣ a
  rw [← hgP, ← hgn, Nat.mul_assoc]
  constructor
  · intro h
    exact hRm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hD h)
  · rintro ⟨b,rfl⟩
    exact Nat.mul_dvd_mul_left D ⟨m*b,by ring⟩

/-- The full marked coprime sum equals the finite linear combination of the
unmarked sums at nR, R=P/gcd(P,n). This covers both endpoints of SS_diag. -/
theorem tuple_peel {ι : Type*} (J : Finset ι) (P : ι → ℕ) (u : ι → ℂ)
    (hs : ∀ i ∈ J, Squarefree (P i)) (N n : ℕ) (C F : ℕ → ℂ)
    (hC : ∀ i j : ℕ, 0 < i → 0 < j → Nat.Coprime i j → C (i*j)=C i*C j) :
    (∑ a ∈ (Finset.Icc 1 N).filter (fun a => Nat.Coprime a n),
       (μ a : ℂ)*C a*F (n*a) * ∑ i ∈ J, if P i ∣ n*a then u i else 0) =
      ∑ i ∈ J, let R := freshPart (P i) n
        u i * (((μ R : ℂ)*C R) * coprimeSum (N/R) (n*R) C F) := by
  classical
  let H := fun a : ℕ => (μ a : ℂ)*C a*F (n*a)
  let R := fun i => freshPart (P i) n
  have fac (i : ι) (hi : i ∈ J) := freshPart_facts (n := n) (hs i hi)
  have hx (a : ℕ) : (if Nat.Coprime a n then
       H a * ∑ i ∈ J, if P i ∣ n*a then u i else 0 else 0) =
       ∑ i ∈ J, u i * (if R i ∣ a then (if Nat.Coprime a n then H a else 0) else 0) := by
    have hsums : (∑ i ∈ J, H a * (if P i ∣ n*a then u i else 0)) =
          ∑ i ∈ J, u i * (if R i ∣ a then H a else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hd : R i ∣ a
      · have hp : P i ∣ n*a := ((fac i hi).2.2 a).mpr hd
        simp [hp,hd,mul_comm]
      · have hp : ¬ P i ∣ n*a := fun h => hd (((fac i hi).2.2 a).mp h)
        simp [hp,hd]
    by_cases h : Nat.Coprime a n
    · simpa only [if_pos h,Finset.mul_sum] using hsums
    · simp [h]
  rw [Finset.sum_filter]
  change (∑ a ∈ Finset.Icc 1 N, if Nat.Coprime a n then
    H a * ∑ i ∈ J, if P i ∣ n*a then u i else 0 else 0) = _
  rw [Finset.sum_congr rfl (fun a _ => hx a), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum]
  exact congrArg (u i * ·) (force_free N n (R i) (fac i hi).2.1 (fac i hi).1 C F hC)

end FortyBoxGram
end
