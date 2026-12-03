/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPrimeBoundary

open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram

/-- After summing a designated fresh prime, the entire boundary layer in
the BHB Möbius estimate has order F(n)/log(y)^2 uniformly in n. -/
theorem summed_errA :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {y L : ℝ} (n r : ℕ), 1 ≤ n → (n:ℝ) ≤ y →
      1 ≤ Real.log y → Real.log y ≤ L →
      ∑ p ∈ ((Finset.Icc 1 ⌊y/n⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ n),
         (Real.log p/L)^(r+1)/(p:ℝ) * BHB.MTP.errA y (n*p)
        ≤ M * BHB.mobiusF (1/32) n / (Real.log y)^2 := by
  obtain ⟨C,hC,hmass⟩ := prime_mark_mass
  let δ : ℝ := 1/32
  let K : ℝ := 1/δ + 2*(Real.log 4+4)
  have hδ : 0 < δ := by norm_num [δ]
  have hK : 0 ≤ K := by
    have h4 := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
    dsimp [K]
    positivity
  refine ⟨3*(K+1+C), by positivity, ?_⟩
  intro y L n r hn hny hy hL
  let X : ℝ := y/n
  let l := Real.log y
  let F := BHB.mobiusF (1/32) n
  let S := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  let a := fun p : ℕ => (Real.log p/L)^(r+1)/(p:ℝ)
  let z := fun p : ℕ => ((p:ℝ)/X)^δ
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hy0 : 0 < y := hn0.trans_le hny
  have hX : 1 ≤ X := (one_le_div hn0).mpr hny
  have hXy : X ≤ y := div_le_self hy0.le hn1
  have hX0 : 0 < X := by linarith
  have hl : 0 < l := by dsimp [l]; linarith
  have hL0 : 0 < L := hl.trans_le hL
  have hXl : Real.log X ≤ L := (Real.log_le_log hX0 hXy).trans hL
  have hF : 0 ≤ F := (BHB.mobiusF_pos (by norm_num : (1/32:ℝ)<1) n).le
  have ha (p : ℕ) : 0 ≤ a p :=
    div_nonneg (pow_nonneg (div_nonneg (Real.log_natCast_nonneg p) hL0.le) _) (Nat.cast_nonneg p)
  have hz (p : ℕ) : 0 ≤ z p := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg p) hX0.le) _
  have hsum : ∑ p ∈ S, a p ≤ 1+C := by
    apply (hmass hX hL0 hXl r).trans
    rw [div_le_iff₀ hL0]
    have hcL : C * 1 ≤ C * L := mul_le_mul_of_nonneg_left (hy.trans hL) hC
    linarith
  have hbound : ∑ p ∈ S, a p*z p ≤ K/l :=
    (prime_mark_boundary hδ hX hL0 hXl r).trans (div_le_div_of_nonneg_left hK hl hL)
  have point (p : ℕ) (hp : p ∈ S.filter (fun p => ¬p ∣ n)) :
      a p * BHB.MTP.errA y (n*p) ≤ 3*F * (a p*z p/l + a p/l^2) := by
    have hp' := Finset.mem_filter.mp hp
    have hprime := (Finset.mem_filter.mp hp'.1).2
    have he : ((n*p:ℕ):ℝ)/y = (p:ℝ)/X := by
      dsimp [X]
      push_cast
      field_simp
      <;> ring
    have hg : BHB.mobiusF (1/32) (n*p) ≤ 3*F :=
      BHB.MT.mobiusF_mul_prime_le hn hprime hp'.2
    unfold BHB.MTP.errA
    rw [he]
    change a p * (_ * (z p/l + 1/l^2)) ≤ _
    calc _ ≤ a p * ((3*F) * (z p/l + 1/l^2)) :=
               mul_le_mul_of_nonneg_left
                 (mul_le_mul_of_nonneg_right hg (add_nonneg (div_nonneg (hz p) hl.le)
                   (one_div_nonneg.mpr (sq_nonneg l)))) (ha p)
         _ = _ := by ring
  have bsum : ∑ p ∈ S, 3*F*(a p*z p/l + a p/l^2) =
      3*F*((∑ p ∈ S, a p*z p)/l + (∑ p ∈ S, a p)/l^2) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  calc _ ≤ ∑ p ∈ S.filter (fun p => ¬p ∣ n), 3*F*(a p*z p/l + a p/l^2) :=
             Finset.sum_le_sum point
       _ ≤ ∑ p ∈ S, 3*F*(a p*z p/l + a p/l^2) :=
             Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
               mul_nonneg (by positivity) (add_nonneg
                 (div_nonneg (mul_nonneg (ha p) (hz p)) hl.le) (div_nonneg (ha p) (sq_nonneg _)))
       _ ≤ 3*F*((K/l)/l + (1+C)/l^2) := by
             rw [bsum]
             exact mul_le_mul_of_nonneg_left
               (add_le_add (div_le_div_of_nonneg_right hbound hl.le)
                  (div_le_div_of_nonneg_right hsum (sq_nonneg l))) (by positivity)
       _ = _ := by change _ = 3*(K+1+C)*F/l^2; field_simp; ring

end FortyBoxGram
end
