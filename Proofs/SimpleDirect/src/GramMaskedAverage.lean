/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramOuterMask
import GramTwoShiftAverage
import GramIncidencePartition

open MeasureTheory BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram

open Classical in
/-- Uniform common-divisor integration including the exact residual mask, at
unequal left and right endpoints. The second error is summably small in
each marked prime owing to its extra factor 1/(p−1). -/
theorem masked_two_shift_outer :
    ∃ C K M : ℝ, 0≤C ∧ 0≤K ∧ 0≤M ∧ ∀ {l ρ : ℝ}, 1≤l → 0 < ρ → ρ*l≤1/100 →
    ∀ e α ν β : ℂ, ‖e‖≤6*ρ → ‖α‖≤ρ → ‖ν‖≤ρ → ‖β‖≤ρ →
    ∀ la lq : ℝ, la ∈ Set.Icc 0 l → lq ∈ Set.Icc 0 l →
    ∀ A Q : ℝ → ℂ, ContDiff ℝ 1 A → ContDiff ℝ 1 Q →
    (∀ x ∈ Set.Icc 0 l, ‖A x‖≤3/l ∧ ‖deriv A x‖≤3/l^2) →
    (∀ x ∈ Set.Icc 0 l, ‖Q x‖≤2/l ∧ ‖deriv Q x‖≤2/l^2) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    let V := min la lq
    let G := fun v => A (la-v)*Q (lq-v)
    ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, if avoids S n
      then commonWeight e α ν β n*G (Real.log n) else 0) -
      ∫ v in (0:ℝ)..V, G v‖ ≤ C/l^2+(K/l^2)*(M+l)*(∑ p ∈ S, 1/((p:ℝ)-1)) := by
  obtain ⟨C,hC,hc⟩ := two_shift_outer
  obtain ⟨K,hK,hk⟩ := uniform_tfac_product
  obtain ⟨M,hM,hm⟩ := outer_mask_cost
  refine ⟨C,6*K,M,hC,by positivity,hM,?_⟩
  intro l ρ hl hρ hρl e α ν β he hα hν hβ la lq hla hlq A Q hA hQ ha hq S hS
  let V := min la lq
  let N := ⌊Real.exp V⌋₊
  let I := Finset.Icc 1 N
  let f := fun m : ℕ => commonWeight e α ν β m*(A (la-Real.log m)*Q (lq-Real.log m))
  let g := fun m : ℕ => (∏ p ∈ m.primeFactors, tfac e α ν β p)*
      (A (la-Real.log m)*Q (lq-Real.log m))
  let J := ∫ v in (0:ℝ)..V, A (la-v)*Q (lq-v)
  have hV0 : 0≤V := le_min hla.1 hlq.1
  have hVl : V≤l := (min_le_left _ _).trans hla.2
  have hN1 : 1≤N := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp hV0)
  have hln (m : ℕ) (hm0 : 0 < m) (hmN : m≤N) : Real.log m≤V := by
    calc _ ≤ Real.log (Real.exp V) := Real.log_le_log (by exact_mod_cast hm0)
             ((Nat.cast_le.mpr hmN).trans (Nat.floor_le (Real.exp_pos V).le))
         _ = _ := Real.log_exp _
  have hlogs := (hln N hN1 (le_refl _)).trans hVl
  have hg (m : ℕ) (hc : m ∈ I) : ‖g m‖ ≤ (6*K)/l^2 := by
    obtain ⟨hn1,hnN⟩ := Finset.mem_Icc.mp hc
    have hm1 := hln m hn1 hnN
    have hm0 := Real.log_natCast_nonneg m
    have ha' := (ha (la-Real.log m) ⟨sub_nonneg.mpr (hm1.trans (min_le_left _ _)),
      (sub_le_self _ hm0).trans hla.2⟩).1
    have hq' := (hq (lq-Real.log m) ⟨sub_nonneg.mpr (hm1.trans (min_le_right _ _)),
      (sub_le_self _ hm0).trans hlq.2⟩).1
    have hpos : 0 < l := by linarith
    dsimp only [g]; rw [norm_mul,norm_mul]
    calc _ ≤ K*((3/l)*(2/l)) := mul_le_mul (hk hρ hρl e α ν β he hα hν hβ m hn1 (hm1.trans hVl))
              (mul_le_mul ha' hq' (norm_nonneg _) (by positivity)) (by positivity) hK
         _ = _ := by ring
  have hpos : 0≤(6*K)/l^2 := by positivity
  have hmass : 0≤∑ p ∈ S, 1/((p:ℝ)-1) := Finset.sum_nonneg fun p hp =>
    one_div_nonneg.mpr (sub_nonneg.mpr (show (1:ℝ) ≤ p by exact_mod_cast (hS p hp).one_le))
  have hbad := hm N S hS g _ hpos hg
  have hbad' : ‖∑ m ∈ I, if ¬avoids S m then f m else 0‖ ≤
       ((6*K)/l^2)*(M+l)*(∑ p ∈ S, 1/((p:ℝ)-1)) := by
    have heq (m : ℕ) : (¬avoids S m) ↔ ∃ p ∈ S, p∣m := by simp [avoids]
    have ff (m : ℕ) : f m = ((BHB.MT.SQ.cw m:ℝ):ℂ)*g m := by dsimp [f,g,commonWeight]; ring
    simp_rw [heq,ff]
    exact hbad.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl M) hlogs) hpos) hmass)
  have hh : ‖(∑ m ∈ I, f m)-J‖≤C/l^2 := hc hl hρ hρl e α ν β he hα hν hβ
    la lq hla hlq A Q hA hQ ha hq
  have split : (∑ m ∈ I, if avoids S m then f m else 0) +
    (∑ m ∈ I, if ¬avoids S m then f m else 0) = ∑ m ∈ I, f m := by
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : avoids S m <;> simp [h]
  change ‖(∑ m ∈ I, if avoids S m then f m else 0)-J‖≤_
  rw [show (∑ m ∈ I, if avoids S m then f m else 0)-J =
    ((∑ m ∈ I, f m)-J)-(∑ m ∈ I, if ¬avoids S m then f m else 0) by rw [←split]; ring]
  exact (norm_sub_le _ _).trans (add_le_add hh hbad')

end FortyBoxGram
end
