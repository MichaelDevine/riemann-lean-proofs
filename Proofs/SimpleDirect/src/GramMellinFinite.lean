/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMellinTransport
import GramTuplePeel

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram

abbrev MellinFamily := FortyBoxMellin.Family

theorem aam_as_sum (g : MellinFamily) (y : ℝ) (lam : ℂ) (n : ℕ) :
    FortyBoxMellin.BHB.MTP.AAn g y lam n =
      coprimeSum ⌊y/n⌋₊ n (aWeight lam) (fun k => (g.taper y k : ℂ)) := by
  rfl

theorem qqm_as_sum (g : MellinFamily) (y : ℝ) (e α ν β w : ℂ) (n : ℕ) :
    FortyBoxMellin.BHB.MTP.QQn g y e α ν β w n =
      coprimeSum ⌊y/n⌋₊ n (qWeight (BHB.MTP.taup e α ν β w)) (fun k => (g.taper y k : ℂ)) := by
  unfold FortyBoxMellin.BHB.MTP.QQn coprimeSum
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold FortyBoxMellin.BHB.MTP.Pm qWeight
  ring

theorem marked_modulus_transfer {ι : Type*} (J : Finset ι) (P : ι → ℕ) (u : ι → ℂ)
    (hs : ∀ i ∈ J, Squarefree (P i)) (y : ℝ) (n : ℕ) (g g₀ : MellinFamily)
    (hW : ∀ a ∈ (Finset.Icc 1 ⌊y/n⌋₊).filter (fun a => Nat.Coprime a n),
       (g.taper y (n*a) : ℂ) =
       (g₀.taper y (n*a) : ℂ) * ∑ i ∈ J, if P i ∣ n*a then u i else 0)
    (C : ℕ → ℂ) (hC : ∀ i j : ℕ, 0 < i → 0 < j → Nat.Coprime i j → C (i*j)=C i*C j) :
    coprimeSum ⌊y/n⌋₊ n C (fun k => (g.taper y k : ℂ)) =
      ∑ i ∈ J, let R := freshPart (P i) n
        u i * (((μ R : ℂ)*C R) *
          coprimeSum ⌊y/((n*R:ℕ):ℝ)⌋₊ (n*R) C (fun k => (g₀.taper y k : ℂ))) := by
  have hf (R : ℕ) : ⌊y/((n*R:ℕ):ℝ)⌋₊ = ⌊y/n⌋₊/R := by
    rw [Nat.floor_div_natCast, Nat.floor_div_natCast, Nat.div_div_eq_div_mul]
  have hmain : coprimeSum ⌊y/n⌋₊ n C (fun k => (g.taper y k : ℂ)) =
    ∑ a ∈ (Finset.Icc 1 ⌊y/n⌋₊).filter (fun a => Nat.Coprime a n),
      (μ a : ℂ)*C a*(g₀.taper y (n*a):ℂ) *
        ∑ i ∈ J, if P i ∣ n*a then u i else 0 := by
      unfold coprimeSum
      refine Finset.sum_congr rfl fun a ha => ?_
      dsimp only
      rw [hW a ha]
      ring
  rw [hmain]
  simp only [hf]
  exact tuple_peel J P u hs ⌊y/n⌋₊ n C (fun k => (g₀.taper y k:ℂ)) hC

theorem aam_mark_transfer {ι : Type*} (J : Finset ι) (P : ι → ℕ) (u : ι → ℂ)
    (hs : ∀ i ∈ J, Squarefree (P i)) (y : ℝ) (n : ℕ) (g g₀ : MellinFamily)
    (hW : ∀ a ∈ (Finset.Icc 1 ⌊y/n⌋₊).filter (fun a => Nat.Coprime a n),
       (g.taper y (n*a) : ℂ) =
       (g₀.taper y (n*a) : ℂ) * ∑ i ∈ J, if P i ∣ n*a then u i else 0) (lam : ℂ) :
    FortyBoxMellin.BHB.MTP.AAn g y lam n =
      ∑ i ∈ J, let R := freshPart (P i) n
        u i * (((μ R : ℂ)*aWeight lam R)*FortyBoxMellin.BHB.MTP.AAn g₀ y lam (n*R)) := by
  simp only [aam_as_sum]
  exact marked_modulus_transfer J P u hs y n g g₀ hW _ (aWeight_mul lam)

theorem qqn_mark_transfer {ι : Type*} (J : Finset ι) (P : ι → ℕ) (u : ι → ℂ)
    (hs : ∀ i ∈ J, Squarefree (P i)) (y : ℝ) (n : ℕ) (g g₀ : MellinFamily)
    (hW : ∀ a ∈ (Finset.Icc 1 ⌊y/n⌋₊).filter (fun a => Nat.Coprime a n),
       (g.taper y (n*a) : ℂ) =
       (g₀.taper y (n*a) : ℂ) * ∑ i ∈ J, if P i ∣ n*a then u i else 0)
    (e α ν β w : ℂ) :
    FortyBoxMellin.BHB.MTP.QQn g y e α ν β w n =
      ∑ i ∈ J, let R := freshPart (P i) n
        u i * (((μ R : ℂ)*qWeight (BHB.MTP.taup e α ν β w) R)*
          FortyBoxMellin.BHB.MTP.QQn g₀ y e α ν β w (n*R)) := by
  simp only [qqm_as_sum]
  exact marked_modulus_transfer J P u hs y n g g₀ hW _ (qWeight_mul _)

end FortyBoxGram
end
