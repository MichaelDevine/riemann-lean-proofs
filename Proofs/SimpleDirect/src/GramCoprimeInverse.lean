/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramFreePrimePeel

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat
noncomputable section
namespace FortyBoxGram

private theorem replace_above (N k n : ℕ) (hkn : k < n) (C F : ℕ → ℂ) (v : ℂ) :
    coprimeSum (N/n) n C (Function.update F k v) = coprimeSum (N/n) n C F := by
  unfold coprimeSum
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have hne : n*a≠k := (hkn.trans_le (Nat.le_mul_of_pos_right n h1)).ne'
  rw [Function.update_of_ne hne]

private theorem replace_at (N n : ℕ) (hn : 0 < n) (hN : n≤N) (C F : ℕ → ℂ)
    (hC : C 1=1) (v : ℂ) :
    coprimeSum (N/n) n C (Function.update F n v) - coprimeSum (N/n) n C F = v-F n := by
  let I := (Finset.Icc 1 (N/n)).filter (fun a => Nat.Coprime a n)
  have hi : 1 ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_refl _,(Nat.le_div_iff_mul_le hn).mpr (by simpa using hN)⟩,
      Nat.coprime_one_left n⟩
  unfold coprimeSum
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem 1 hi]
  · simp [hC]
  · intro a _ h
    have hne : n*a≠n := fun he => h (Nat.eq_of_mul_eq_mul_left hn
      (show n*a=n*1 by simpa using he))
    simp [Function.update_of_ne hne]

/-- The finite transform has unit diagonal on the retained moduli.
Surjectivity therefore applies the exact coefficient-marking formulas to
arbitrary comparison profiles, conditional only on the true C(1)=1. -/
theorem coprime_transform_surjective (N : ℕ) (C H : ℕ → ℂ) (hC : C 1=1) :
    ∃ F : ℕ → ℂ, ∀ n : ℕ, 0 < n → n≤N → coprimeSum (N/n) n C F = H n := by
  have step (b : ℕ) : b≤N → ∃ F : ℕ → ℂ, ∀ n : ℕ, 0 < n → n≤N → N < n+b →
        coprimeSum (N/n) n C F=H n := by
    induction b with
    | zero =>
      intro _
      refine ⟨fun _ => 0,fun n _ hn hn' => ?_⟩
      omega
    | succ b ih =>
      intro hb
      obtain ⟨F,hF⟩ := ih (by omega)
      let k := N-b
      let v := H k - coprimeSum (N/k) k C F + F k
      refine ⟨Function.update F k v,?_⟩
      intro n hn hny hnew
      by_cases he : n=k
      · subst n
        have h := replace_at N k hn hny C F hC v
        dsimp only [v] at h
        linear_combination h
      · have hk : k < n := by dsimp [k] at he ⊢; omega
        rw [replace_above N k n hk]
        apply hF n hn hny
        dsimp [k] at hk
        omega
  obtain ⟨F,hF⟩ := step N (le_refl _)
  exact ⟨F,fun n hn hny => hF n hn hny (by omega)⟩

end FortyBoxGram
end
