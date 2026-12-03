/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer035
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_D9_Long_LargeCond

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace LargeCondAux

open BHB.Arith

theorem pairSet_bounds {T : ℝ} {n : ℕ} (hn : n ∈ pairSet T) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ θ * T ^ θ := by
  unfold pairSet at hn
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hn
  have hpq' := (Finset.mem_filter.mp hpq).1
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq'
  have hp' := Asm.mem_Krange (Finset.mem_filter.mp hp).1
  have hq' := Asm.mem_Krange (Finset.mem_filter.mp hq).1
  simp only at hp' hq' ⊢
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  push_cast
  exact mul_le_mul hp'.2 hq'.2 (Nat.cast_nonneg q) ((Nat.cast_nonneg p).trans hp'.2)

theorem rpow_theta_sq {T : ℝ} (hT : 0 < T) : T ^ θ * T ^ θ = T ^ (2 * θ) := by
  rw [← Real.rpow_add hT]; ring_nf

theorem abs_cU_le {T : ℝ} (hT : 1 < T) {m : ℕ} (hm : 1 ≤ m) (hmT : (m : ℝ) ≤ T) : |cU T m| ≤ 1 := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 : 0 ≤ Real.log m / Real.log T := div_nonneg (Real.log_natCast_nonneg m) hL.le
  have hx1 : Real.log m / Real.log T ≤ 1 := by
    rw [div_le_one hL]; exact Real.log_le_log hm0 hmT
  set x := Real.log m / Real.log T
  show |vcoef fU T m| ≤ 1
  unfold vcoef fU
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) hx0]

theorem abs_ycoef_le_two {T : ℝ} (hT : 1 < T) (n : ℕ) : |ycoef T n| ≤ 2 := by
  unfold ycoef
  split_ifs with hn
  · have hT0 : 0 < T := by linarith
    obtain ⟨hn1, hnT⟩ := pairSet_bounds hn
    have hθ : T ^ θ * T ^ θ ≤ T := by
      rw [rpow_theta_sq hT0]
      exact (Real.rpow_le_rpow_of_exponent_le hT.le
        (by norm_num [θ, ShortProbe.RealResidual.lengthExponent])).trans_eq (Real.rpow_one T)
    have hn0 : n ≠ 0 := by omega
    have hmf : 1 ≤ n.minFac := Nat.minFac_pos n
    have hmfn : n.minFac ≤ n := Nat.minFac_le (by omega)
    have hq1 : 1 ≤ n / n.minFac := Nat.div_pos hmfn hmf
    have hqn : n / n.minFac ≤ n := Nat.div_le_self n _
    have h1 := abs_cU_le hT hmf ((by exact_mod_cast hmfn : (n.minFac : ℝ) ≤ n).trans (hnT.trans hθ))
    have h2 := abs_cU_le hT hq1 ((by exact_mod_cast hqn : ((n / n.minFac : ℕ) : ℝ) ≤ n).trans (hnT.trans hθ))
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg (cU T n.minFac), abs_nonneg (cU T (n / n.minFac))]
  · rw [abs_zero]; norm_num

theorem ylong_zero (T : ℝ) (hT : 0 < T) : ylong T 0 = 0 := by
  unfold ylong
  rw [if_neg]
  intro h
  have h2 := (Finset.mem_filter.mp h).2
  have : (0 : ℝ) < T ^ βc := Real.rpow_pos_of_pos hT _
  push_cast at h2
  linarith

theorem abs_ylong_le {T : ℝ} (hT : 1 < T) (n : ℕ) : |ylong T n| ≤ 2 := by
  unfold ylong
  split_ifs
  · exact abs_ycoef_le_two hT n
  · rw [abs_zero]; norm_num

theorem DB_rd_of_bdd {a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha0 : a 0 = 0) (hab : ∀ n, |a n| ≤ B)
    (g r : ℕ) : DB 2 B (rd a g r) := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · unfold rd
    rw [mul_zero, ha0, ite_self, abs_zero, dtau_zero_right, mul_zero]
  · have h1 : 1 ≤ (1 + Real.log m) ^ 2 := one_le_pow₀ (one_le_one_add_log_natCast m)
    have h2 : 1 ≤ dtau 2 m := one_le_dtau (by norm_num) hm.ne'
    have h3 : |rd a g r m| ≤ B := by
      unfold rd
      split_ifs
      · exact hab _
      · rw [abs_zero]; exact hB
    calc |rd a g r m| ≤ B := h3
      _ = B * 1 * 1 := by ring
      _ ≤ B * (1 + Real.log m) ^ 2 * dtau 2 m :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hB) h2 zero_le_one (by positivity)

theorem suppLe_mono {X Y : ℝ} {a : ℕ → ℝ} (ha : SuppLe X a) (h : X ≤ Y) : SuppLe Y a :=
  fun n hn => ha n (lt_of_le_of_lt h hn)

theorem X0_le_A0_mul {T : ℝ} (hT : 1 ≤ T) : X0 θ T ≤ A0 θ T * T ^ βc := by
  have hT0 : 0 < T := by linarith
  unfold X0 A0
  rw [← Real.rpow_add hT0]
  exact Real.rpow_le_rpow_of_exponent_le hT
    (by norm_num [eps, θ, ShortProbe.RealResidual.lengthExponent])

theorem two_theta_le_A0 {T : ℝ} (hT : 1 ≤ T) : T ^ θ * T ^ θ ≤ A0 θ T := by
  have hT0 : 0 < T := by linarith
  rw [rpow_theta_sq hT0]
  unfold A0
  exact Real.rpow_le_rpow_of_exponent_le hT
    (by norm_num [eps, θ, ShortProbe.RealResidual.lengthExponent])

theorem ylong_suppGt {T : ℝ} : SuppGt (T ^ βc) (ylong T) := by
  intro n hn
  unfold ylong
  rw [if_neg]
  intro h
  have h2 := (Finset.mem_filter.mp h).2
  linarith

theorem ylong_suppLe {T : ℝ} (hT : 1 ≤ T) : SuppLe (A0 θ T) (ylong T) := by
  intro n hn
  unfold ylong
  rw [if_neg]
  intro h
  have h2 := (pairSet_bounds (Finset.mem_filter.mp h).1).2
  linarith [two_theta_le_A0 hT]

theorem ylong_DB_two {T : ℝ} (hT : 1 < T) : DB 2 2 (ylong T) := by
  have h := DB_rd_of_bdd (by norm_num) (ylong_zero T (by linarith)) (abs_ylong_le hT) 1 1
  have he : rd (ylong T) 1 1 = ylong T := by
    funext m; simp [rd]
  rwa [he] at h

end LargeCondAux

open BHB.Arith LargeCondAux

theorem ylong_DB : ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 1 < T → BHB.Arith.DB 2 B (ylong T) :=
  ⟨2, by norm_num, fun _ hT => ylong_DB_two hT⟩

theorem large_conductor_band_V {θ' : ℝ} (hθ : 0 < θ') (hθ' : θ' < 1/2)
    (H : ℝ → ℝ) (hH : BHB.Arith.Adm H) (s : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g : ℕ) (V B D : ℝ) (p a : ℕ → ℝ),
      1 ≤ g → 0 ≤ B → 0 ≤ D → BHB.Arith.X0 θ' T ≤ BHB.Arith.A0 θ' T * V →
      BHB.Arith.DB s B p → BHB.Arith.DB s D a →
      BHB.Arith.SuppGt (V / g) p → BHB.Arith.SuppLe (BHB.Arith.A0 θ' T) p →
      BHB.Arith.LCB θ' H T g (BHB.Arith.dconv p a) (C * B * D * Real.log T ^ c) := by
  obtain ⟨C₁,T₁,c,hC₁,h₁⟩ := LCB_typeII hθ hθ' H hH s
  obtain ⟨C₂,T₂,hC₂,h₂⟩ := LCB_tail hθ hθ' H hH (s+s)
  refine ⟨C₁+C₂, max (max T₁ T₂) (Real.exp 1), c, by positivity, ?_⟩
  intro T hT g V B D p a hg hB hD hV hp ha hlow hupp
  have he : Real.exp 1 ≤ T := (le_max_right ..).trans hT
  have hT1 : 1 ≤ T := (by linarith [Real.add_one_le_exp (1:ℝ)] : 1 ≤ Real.exp 1).trans he
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hA : 0 ≤ A0 θ' T := by unfold A0; positivity
  have hA' : 0 < A0 θ' T := by unfold A0; positivity
  have hX : 0 < X0 θ' T := by unfold X0; positivity
  have hV0 : 0 ≤ V := by
    by_contra hneg
    nlinarith [mul_neg_of_pos_of_neg hA' (not_le.mp hneg)]
  have hdb := hp.dconv (ha.cut hD (A0 θ' T)) hB hD
  have hdb' := hp.dconv (ha.cutgt hD (A0 θ' T)) hB hD
  have hsup : SuppGt (X0 θ' T / g) (dconv p (cutgt (A0 θ' T) a)) := by
    apply T2.suppGt_mono (hlow.dconv (SuppGt_cutgt (A0 θ' T) a) (by positivity) hA)
    rw [div_mul_eq_mul_div, mul_comm V]
    exact div_le_div_of_nonneg_right hV hg0.le
  have hsmall := h₁ T ((le_max_left T₁ T₂).trans ((le_max_left ..).trans hT)) g B D p
    (cut (A0 θ' T) a) hg hB hD hp (ha.cut hD _) hupp (SuppLe_cut _ _)
  have htail := h₂ T ((le_max_right T₁ T₂).trans ((le_max_left ..).trans hT)) g (B*D)
    _ hg (mul_nonneg hB hD) hdb' hsup
  have hh := T2.LCB_add hH hT0 ⟨_,_,hdb⟩ ⟨_,_,hdb'⟩ hsmall htail
  rw [← dconv_add_right, cut_add_cutgt] at hh
  apply LCB.mono hh _ hT0
  have hc := one_le_pow₀ hL (n := c)
  have hpos : 0 ≤ C₂*(B*D) := by positivity
  have hbd := (div_le_self hpos hT1).trans (le_mul_of_one_le_right hpos hc)
  linarith only [hbd]

theorem lcu_long {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) :
    ∃ (C : ℝ) (c : ℕ), 0 < C ∧ ∀ᶠ T in atTop,
      BHB.Arith.LCU θ H T (BHB.Arith.dconv (ylong T) BHB.MT.kap2) (C * Real.log T ^ c) := by
  have hθ0 : (0 : ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hθ1 : θ < 1 / 2 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  obtain ⟨C, T₀, c, hC, hband⟩ := large_conductor_band_V hθ0 hθ1 H hH 2
  refine ⟨8 * C, c + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 1)] with T hT₀ he
  have hTpos : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 ≤ T := (Real.log_nonneg_iff hTpos).mp (by linarith)
  have hT1' : 1 < T := by
    rcases hT1.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_one] at hL; linarith
  intro g r Q hg hr hQ hcap

  have hgn : g ≤ g * r * Q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right (g*r) hQ)
  have hgT : (g:ℝ) ≤ T := (show (g:ℝ) ≤ (g*r*Q:ℕ) by exact_mod_cast hgn).trans
      (hcap.trans ((Real.rpow_le_rpow_of_exponent_le hT1 (hθ1.le.trans (by norm_num))).trans_eq
        (Real.rpow_one T)))
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hglog : Real.log g ≤ Real.log T := Real.log_le_log (by linarith) hgT

  let b : ℕ → ℕ → ℝ := fun g₁ =>
    dconv (rd (ylong T) g₁ (r * (g / g₁))) (rd BHB.MT.kap2 (g / g₁) r)
  let K : ℕ → ℝ := fun g₁ => C * 2 * (1 + Real.log (g / g₁ : ℕ)) ^ 2 * Real.log T ^ c
  have hdiv : ∀ g₁ ∈ g.divisors, 1 ≤ g₁ ∧ 1 ≤ g / g₁ ∧ g₁ ≤ g ∧ g / g₁ ≤ g := by
    intro g₁ hg₁
    have h1 := Nat.pos_of_mem_divisors hg₁
    have h2 := Nat.dvd_of_mem_divisors hg₁
    exact ⟨h1, Nat.div_pos (Nat.divisor_le hg₁) h1, Nat.divisor_le hg₁, Nat.div_le_self _ _⟩
  have hdb : ∀ g₁ ∈ g.divisors, ∃ (s : ℕ) (B : ℝ), DB s B (b g₁) := by
    intro g₁ hg₁
    obtain ⟨_, h2, _, _⟩ := hdiv g₁ hg₁
    exact ⟨_, _, (DB_rd_of_bdd (by norm_num) (ylong_zero T hTpos) (abs_ylong_le hT1') g₁
      (r * (g / g₁))).dconv (HighPrime.reduced_kap2_DB h2 r) (by norm_num) (sq_nonneg _)⟩
  have hlcb : ∀ g₁ ∈ g.divisors, LCB θ H T g (b g₁) (K g₁) := by
    intro g₁ hg₁
    obtain ⟨h1, h2, h3, _⟩ := hdiv g₁ hg₁
    have hg₁0 : (0:ℝ) < g₁ := by exact_mod_cast h1
    have hlow : SuppGt (T ^ βc / g) (rd (ylong T) g₁ (r * (g / g₁))) := by
      apply T2.suppGt_mono (ylong_suppGt.rd h1 _)
      exact div_le_div_of_nonneg_left (by positivity) hg₁0 (by exact_mod_cast h3)
    have hupp : SuppLe (A0 θ T) (rd (ylong T) g₁ (r * (g / g₁))) := by
      apply suppLe_mono ((ylong_suppLe hT1).rd h1 _)
      exact div_le_self (by unfold A0; positivity) (by exact_mod_cast h1)
    exact hband T hT₀ g (T ^ βc) 2 _ _ _ hg (by norm_num) (sq_nonneg _) (X0_le_A0_mul hT1)
      (DB_rd_of_bdd (by norm_num) (ylong_zero T hTpos) (abs_ylong_le hT1') g₁ _)
      (HighPrime.reduced_kap2_DB h2 r) hlow hupp
  have hsum := LCB.sum hH hTpos g.divisors b K hdb hlcb
  have hrd : rd (dconv (ylong T) BHB.MT.kap2) g r = fun m => ∑ g₁ ∈ g.divisors, b g₁ m :=
    rd_dconv (ylong T) BHB.MT.kap2 hg r
  rw [hrd]

  have hKle : ∑ g₁ ∈ g.divisors, K g₁ ≤ wt g r * (8 * C * Real.log T ^ (c + 2)) := by
    have hterm : ∀ g₁ ∈ g.divisors, K g₁ ≤ 8 * C * Real.log T ^ (c + 2) := by
      intro g₁ hg₁
      obtain ⟨_, h2, _, h4⟩ := hdiv g₁ hg₁
      have hl0 := Real.log_natCast_nonneg (g / g₁)
      have hl : Real.log (g / g₁ : ℕ) ≤ Real.log T :=
        (Real.log_le_log (by exact_mod_cast h2) (by exact_mod_cast h4)).trans hglog
      have hsq : (1 + Real.log (g / g₁ : ℕ)) ^ 2 ≤ 4 * Real.log T ^ 2 := by nlinarith
      have hc0 : 0 ≤ Real.log T ^ c := pow_nonneg (by linarith) c
      calc K g₁ = 2 * C * (1 + Real.log (g / g₁ : ℕ)) ^ 2 * Real.log T ^ c := by
            simp only [K]; ring
        _ ≤ 2 * C * (4 * Real.log T ^ 2) * Real.log T ^ c := by gcongr
        _ = 8 * C * Real.log T ^ (c + 2) := by rw [pow_add]; ring
    have hcard : (g.divisors.card : ℝ) ≤ wt g r := by
      rw [← dtau_two]
      have h1 : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
      have h2 : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
      unfold wt
      calc dtau 2 g = dtau 2 g ^ 1 * 1 := by ring
        _ ≤ dtau 2 g ^ 16 * dtau 2 r ^ 8 :=
          mul_le_mul (pow_le_pow_right₀ h1 (by norm_num)) (one_le_pow₀ h2) zero_le_one
            (by positivity)
    calc ∑ g₁ ∈ g.divisors, K g₁ ≤ ∑ _g₁ ∈ g.divisors, 8 * C * Real.log T ^ (c + 2) :=
          Finset.sum_le_sum hterm
      _ = (g.divisors.card : ℝ) * (8 * C * Real.log T ^ (c + 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ wt g r * (8 * C * Real.log T ^ (c + 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  refine (hsum r Q hr hQ hcap).trans ?_
  have hnn : 0 ≤ (r:ℝ) * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)) := by positivity
  calc (∑ g₁ ∈ g.divisors, K g₁) * (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)))
      ≤ (wt g r * (8 * C * Real.log T ^ (c + 2))) *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))) :=
        mul_le_mul_of_nonneg_right hKle hnn
    _ = 8 * C * Real.log T ^ (c + 2) * wt g r *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))) := by ring

end D9
end
end Src_D9_Long_LargeCond

section Src_D9_Long_SmallCond

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace L3

theorem card_primeFactors_le_log (n : ℕ) : n.primeFactors.card ≤ Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

end L3

theorem prime_weighted_dyad_masked (A : ℕ) (hA : 0 < A) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ Real.log X ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      ∀ (a b : ℕ) (f : ℕ → ℝ) (Mf : ℝ), X ≤ a → a < b → (b : ℝ) ≤ 2 * X →
        (∀ n ∈ Finset.Ioc a b, |f n| ≤ Mf) →
        ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm), f n • ReflectedSmall.primeTwist χ n‖ ≤
          (|f b| + |f (a+1)| + (∑ i ∈ Finset.Ioc a (b-1), |f (i+1) - f i|)) * (C * X / Real.log X ^ A)
            + Nat.log 2 Dm * Mf * Real.log (2 * X) := by
  obtain ⟨C, X₀, hC, hX₀, h⟩ := ReflectedSmall.prime_weighted_dyad A hA
  refine ⟨C, X₀, hC, hX₀, ?_⟩
  intro X hX q hq hqX χ hχ Dm hDm a b f Mf ha hab hb hf
  have hX₁ : 1 < X := by linarith
  have hfull := h X hX q hq hqX χ hχ a b f ha hab hb
  set I := Finset.Ioc a b
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hf (a + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))
  have hlog2X : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hsplit := Finset.sum_filter_add_sum_filter_not I (fun n => Nat.Coprime n Dm)
    (fun n => f n • ReflectedSmall.primeTwist χ n)
  rw [eq_sub_of_add_eq hsplit]
  refine (norm_sub_le _ _).trans (add_le_add hfull ?_)

  have hterm (n : ℕ) (hn : n ∈ I.filter (fun n => ¬ Nat.Coprime n Dm)) :
      ‖f n • ReflectedSmall.primeTwist χ n‖ ≤
        if n ∈ Dm.primeFactors then Mf * Real.log (2 * X) else 0 := by
    obtain ⟨hnI, hnc⟩ := Finset.mem_filter.mp hn
    have hnI' := Finset.mem_Ioc.mp hnI
    by_cases hp : n.Prime
    · have hmem : n ∈ Dm.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (Nat.Prime.dvd_iff_not_coprime hp).mpr hnc, by omega⟩
      rw [if_pos hmem]
      unfold ReflectedSmall.primeTwist
      rw [if_pos hp, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hp.one_lt.le
      have hlogn : |Real.log n| ≤ Real.log (2 * X) := by
        rw [abs_of_nonneg (Real.log_nonneg hn1)]
        exact Real.log_le_log (by linarith) ((show (n : ℝ) ≤ b by exact_mod_cast hnI'.2).trans hb)
      have hχn := χ.norm_le_one (n : ZMod q)
      calc |f n| * (|Real.log n| * ‖χ (n : ZMod q)‖) ≤ Mf * (Real.log (2 * X) * 1) :=
            mul_le_mul (hf n hnI) (mul_le_mul hlogn hχn (norm_nonneg _) hlog2X)
              (by positivity) hMf
        _ = Mf * Real.log (2 * X) := by ring
    · unfold ReflectedSmall.primeTwist
      rw [if_neg hp, smul_zero, norm_zero]
      split_ifs <;> positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((I.filter (fun n => ¬ Nat.Coprime n Dm)).filter (fun n => n ∈ Dm.primeFactors)).card
      ≤ Nat.log 2 Dm :=
    (Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)).trans
      (L3.card_primeFactors_le_log Dm)
  have hcard' : (((I.filter (fun n => ¬ Nat.Coprime n Dm)).filter
      (fun n => n ∈ Dm.primeFactors)).card : ℝ) ≤ Nat.log 2 Dm := by exact_mod_cast hcard
  calc _ ≤ (Nat.log 2 Dm : ℝ) * (Mf * Real.log (2 * X)) :=
        mul_le_mul_of_nonneg_right hcard' (mul_nonneg hMf hlog2X)
    _ = _ := by ring

namespace L3
open BHB.Arith ReflectedSmall

theorem fU_abs_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |fU x| ≤ 1 := by
  unfold fU
  rw [abs_le]
  constructor <;> nlinarith

theorem fU_hasDerivAt (x : ℝ) : HasDerivAt fU (-(1/5) - 9 * x / 10) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
  have h := ((h1.div_const 5).const_sub 1).sub (h2.const_mul (9/20))
  have hf : fU = fun t => 1 - t/5 - 9/20 * t^2 := by funext t; unfold fU; ring
  rw [hf]
  exact h.congr_deriv (by ring)

theorem fU_deriv_abs_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |-(1/5) - 9 * x / 10| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith

theorem variation_on_dyad {X U V : ℝ} {a b : ℕ} (hX : 0 < X) (ha : X ≤ a)
    (hab : a < b) (hb : (b:ℝ) ≤ 2*X) (f f' : ℝ → ℝ)
    (hf : ∀ y ∈ Set.Icc (a:ℝ) b, |f y| ≤ U)
    (hd : ∀ y ∈ Set.Icc (a:ℝ) b, HasDerivAt f (f' y) y)
    (hV : 0 ≤ V) (hv : ∀ y ∈ Set.Icc (a:ℝ) b, |f' y| ≤ V/X) :
    |f b|+|f (a+1)|+(∑ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i|) ≤ 2*U+V := by
  have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have hv₀ := div_nonneg hV hX.le
  have hsum : (∑ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i|) ≤ V := by
    have hstep (i : ℕ) (hi : i ∈ Finset.Ioc a (b-1)) : |f ((i:ℝ)+1)-f i| ≤ V/X := by
      have hi' := Finset.mem_Ioc.mp hi
      have hlo : (a:ℝ) ≤ i := by exact_mod_cast hi'.1.le
      have hup : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b by omega)
      have hsub := Set.Icc_subset_Icc hlo hup
      have he := norm_image_sub_le_of_norm_deriv_le_segment' (a:=(i:ℝ)) (b:=(i:ℝ)+1)
        (fun y hy => (hd y (hsub hy)).hasDerivWithinAt)
        (fun y hy => (Real.norm_eq_abs _).trans_le (hv y (hsub (Set.Ico_subset_Icc_self hy))))
        ((i:ℝ)+1) ⟨by linarith,le_rfl⟩
      simpa only [Real.norm_eq_abs,add_sub_cancel_left,mul_one] using he
    have hc : ((Finset.Ioc a (b-1)).card:ℝ) ≤ X := by
      rw [Nat.card_Ioc]
      have ha' : a ≤ b-1 := by omega
      rw [Nat.cast_sub ha']
      have hc' : ((b-1:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
      linarith
    calc
      _ ≤ ∑ _i ∈ Finset.Ioc a (b-1), V/X := Finset.sum_le_sum hstep
      _ = ((Finset.Ioc a (b-1)).card:ℝ)*(V/X) := by simp
      _ ≤ X*(V/X) := mul_le_mul_of_nonneg_right hc hv₀
      _ = V := by field_simp
  linarith only [hsum,hf b ⟨by linarith,le_rfl⟩,hf ((a:ℝ)+1) ⟨by linarith,hab'⟩]

theorem taper_dyad (P d : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (a b : ℕ) (D v : ℝ), X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 0 ≤ v →
        ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (fU (Real.log n/D)*H (v*n)) • primeTwist χ n‖ ≤
          C*(X/Real.log X^P)/(1+v*X)^d := by
  obtain ⟨C,X₀,hC,hX₀,hw⟩ := prime_weighted_dyad_masked P hP
  obtain ⟨X₁,hX₁,he⟩ := eventually_rpow_neg_mul_log_pow_le (show (0:ℝ) < 1 by norm_num) (P+4)
  obtain ⟨C₀,h₀⟩ := hH.decay d
  obtain ⟨H',hd,_,hdec⟩ := hH.deriv
  obtain ⟨C₁,h₁⟩ := hdec (d+1)
  let K := 1+|C₀|+|C₁|
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₀ : C₀ ≤ K := by dsimp [K]; linarith [le_abs_self C₀,abs_nonneg C₁]
  have hK₁ : C₁ ≤ K := by dsimp [K]; linarith [le_abs_self C₁,abs_nonneg C₀]
  refine ⟨(5*C+1)*K,max (max X₀ X₁) 8,by positivity,(le_max_right _ _).trans' (by norm_num),?_⟩
  intro X hX q hq hqX χ hχ Dm hDm hlogDm a b D v ha hab hb hD htop hv
  have hX8 : 8 ≤ X := (le_max_right _ _).trans hX
  have hXX₀ : X₀ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXX₁ : X₁ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX₁' : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hDpos : 0 < D := by linarith
  have hbase : 0 < 1+v*X := by positivity
  have hLX := Real.log_pos hX₁'
  let U := K/(1+v*X)^d
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let f := fun y : ℝ => fU (Real.log y/D)*H (v*y)
  let f' := fun y : ℝ => ((-(1/5) - 9*(Real.log y/D)/10)*(y⁻¹/D))*H (v*y)+fU (Real.log y/D)*(H' (v*y)*v)
  have hpair (y : ℝ) (hy : y ∈ Set.Icc (a:ℝ) b) :
      |f y| ≤ U ∧ HasDerivAt f (f' y) y ∧ |f' y| ≤ (3*U)/X := by
    have hxy := ha.trans hy.1
    have hypos := hXpos.trans_le hxy
    have hbase' : 1+v*X ≤ 1+v*y := by gcongr
    have hp := pow_le_pow_left₀ hbase.le hbase' d
    have hlog := Real.log_nonneg (hX₁'.le.trans hxy)
    have hu : Real.log y/D ≤ 1 := (div_le_one hDpos).mpr ((Real.log_le_log hypos hy.2).trans htop)
    have hu₀ : 0 ≤ Real.log y/D := div_nonneg hlog hDpos.le
    have ht : |fU (Real.log y/D)| ≤ 1 := fU_abs_le hu₀ hu
    have ht' := fU_deriv_abs_le hu₀ hu
    have hH₀ : |H (v*y)| ≤ U := (h₀ _ (mul_nonneg hv hypos.le)).trans
      (div_le_div₀ hK.le hK₀ (pow_pos hbase _) hp)
    have hdH : |H' (v*y)| ≤ U/(1+v*X) := by
      dsimp [U]
      rw [div_div,← pow_succ]
      exact (h₁ _ (mul_nonneg hv hypos.le)).trans (div_le_div₀ hK.le hK₁ (pow_pos hbase _)
        (pow_le_pow_left₀ hbase.le hbase' _))
    have hd₀ : |y⁻¹/D| ≤ 1/X := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) hD).trans (by simpa only [one_div] using inv_anti₀ hXpos hxy)
    have hd₁ : U/(1+v*X)*v ≤ U/X := by
      rw [le_div_iff₀ hXpos,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ hbase]
      nlinarith only [hU]
    refine ⟨(abs_mul ..).le.trans (by simpa using mul_le_mul ht hH₀ (abs_nonneg _) zero_le_one),?_,?_⟩
    · have inner : HasDerivAt (fun t : ℝ => v*t) v y := by simpa using (hasDerivAt_id y).const_mul v
      have hlg : HasDerivAt (fun t : ℝ => Real.log t/D) (y⁻¹/D) y :=
        (Real.hasDerivAt_log hypos.ne').div_const D
      have taper := (fU_hasDerivAt (Real.log y/D)).comp y hlg
      exact taper.mul ((hd (v*y)).comp y inner)
    · dsimp [f']
      apply (abs_add_le ..).trans
      simp only [abs_mul,abs_of_nonneg hv]
      have he₁ := mul_le_mul (mul_le_mul ht' hd₀ (abs_nonneg _) (by norm_num)) hH₀ (abs_nonneg _)
        (by positivity)
      have hi := mul_le_mul ht ((mul_le_mul_of_nonneg_right hdH hv).trans hd₁) (by positivity) zero_le_one
      calc _ ≤ 2*(1/X)*U+1*(U/X) := add_le_add he₁ hi
        _ = (3*U)/X := by ring
  have hvsum := variation_on_dyad hXpos ha hab hb f f' (fun y hy => (hpair y hy).1)
    (fun y hy => (hpair y hy).2.1) (by positivity) (fun y hy => (hpair y hy).2.2)
  have hMf : ∀ n ∈ Finset.Ioc a b, |(fun i : ℕ => f i) n| ≤ U := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    exact (hpair n ⟨by exact_mod_cast hn'.1.le,by exact_mod_cast hn'.2⟩).1
  have hm := hw X hXX₀ q hq hqX χ hχ Dm hDm a b (fun i => f i) U ha hab hb hMf
  push_cast at hm

  have hlog2 : Real.log (2*X) ≤ 2*Real.log X := by
    rw [← Real.log_rpow hXpos, Real.rpow_two]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hLX2 : 2 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp 1 * Real.exp 1 ≤ 2.7182818286 * 2.7182818286 :=
      mul_le_mul h1.le h1.le h0.le (by norm_num)
    linarith
  have hbig : 2*Real.log X^(P+3) ≤ X := by
    have h := he X hXX₁
    rw [Real.rpow_neg hXpos.le, Real.rpow_one, inv_mul_le_iff₀ hXpos, mul_one] at h
    calc 2*Real.log X^(P+3) ≤ Real.log X*Real.log X^(P+3) :=
          mul_le_mul_of_nonneg_right hLX2 (by positivity)
      _ = Real.log X^(P+4) := by ring
      _ ≤ X := h
  have hmask : (Nat.log 2 Dm : ℝ)*U*Real.log (2*X) ≤ U*(X/Real.log X^P) := by
    have h1 : (Nat.log 2 Dm : ℝ)*Real.log (2*X) ≤ Real.log X^2*(2*Real.log X) :=
      mul_le_mul hlogDm hlog2 (Real.log_nonneg (by linarith)) (by positivity)
    have h2 : Real.log X^2*(2*Real.log X) ≤ X/Real.log X^P := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.log X^2*(2*Real.log X)*Real.log X^P = 2*Real.log X^(P+3) := by ring
        _ ≤ X := hbig
    calc (Nat.log 2 Dm : ℝ)*U*Real.log (2*X) = U*((Nat.log 2 Dm : ℝ)*Real.log (2*X)) := by ring
      _ ≤ U*(X/Real.log X^P) := mul_le_mul_of_nonneg_left (h1.trans h2) hU
  apply hm.trans
  calc
    _ ≤ (2*U+3*U)*(C*X/Real.log X^P)+U*(X/Real.log X^P) := by
      refine add_le_add (mul_le_mul_of_nonneg_right hvsum (by positivity)) hmask
    _ = _ := by dsimp [U]; ring

theorem taper_series (P : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (g r a b : ℕ) (D Y : ℝ), 1 ≤ g → X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 1 ≤ Y →
        Summable (fun j : ℕ => (rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (fU (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)) ∧
        (∑' j : ℕ, ‖(rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (fU (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖) ≤
          C*(1+Real.log g)^2*(X*Y)/Real.log X^P*(1+Real.log Y)^4 := by
  obtain ⟨C,X₀,hC,hX₀,h⟩ := taper_dyad P 6 hP H hH
  obtain ⟨K,hK,hk⟩ := DB.tsum_decay_le 2
  refine ⟨C*K,X₀,mul_pos hC hK,hX₀,?_⟩
  intro X hX q hq hqx χ hχ Dm hDm hlD g r a b D Y hg ha hab hb hD ht hY
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hy : 0 < Y := by linarith
  let z := rd BHB.MT.kap2 g r
  have hz := HighPrime.reduced_kap2_DB hg r
  let B := C*(X/Real.log X^P)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs₂ := hz.summable_decay (c:=1/Y) (by positivity)
  have hs : Summable (fun j : ℕ => |z j|/(1+j/Y)^6) := by
    apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs₂
    intro j
    have hbase : 1 ≤ 1+(j:ℝ)/Y := le_add_of_nonneg_right (by positivity)
    rw [show 1+(1/Y)*(j:ℝ)=1+j/Y by ring]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_right₀ hbase (by decide : 2 ≤ 6))
  have hmajor (j : ℕ) :
      ‖(z j:ℂ)*χ (j:ZMod q)*(∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
        (fU (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖ ≤ B*(|z j|/(1+j/Y)^6) := by
    have hp := h X hX q hq hqx χ hχ Dm hDm hlD a b D (j/(X*Y)) ha hab hb hD ht (by positivity)
    rw [show (j:ℝ)/(X*Y)*X=j/Y by field_simp] at hp
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
      hp (norm_nonneg _) (abs_nonneg _)).trans_eq (by dsimp [B]; ring)
  have hs' := hs.mul_left B
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hmajor hs'
  refine ⟨hn.of_norm,?_⟩
  apply (hn.tsum_le_tsum hmajor hs').trans
  rw [tsum_mul_left]
  have hbd := hk ((1+Real.log g)^2) z (sq_nonneg _) hz Y hY
  exact (mul_le_mul_of_nonneg_left hbd hB).trans_eq (by dsimp [B]; ring)

def blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (D S : ℝ) (a b j : ℕ) : ℂ :=
  (rd BHB.MT.kap2 g r j : ℂ) * χ (j : ZMod q) *
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
      (fU (Real.log n / D) * H ((j : ℝ) / S * n)) • primeTwist χ n

theorem add_blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (D S : ℝ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    blk H χ g r Dm D S a c j = blk H χ g r Dm D S a b j + blk H χ g r Dm D S b c j := by
  unfold blk
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)), mul_add]

theorem blocks (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (D S : ℝ)
    {b U : ℕ} (hb : 0 < b) {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ a u : ℕ, b ≤ a → a < u → u ≤ U → u ≤ 2*a →
      Summable (blk H χ g r Dm D S a u) ∧ ‖∑' j, blk H χ g r Dm D S a u j‖ ≤ E) :
    Summable (blk H χ g r Dm D S b U) ∧
      ‖∑' j, blk H χ g r Dm D S b U j‖ ≤ (Nat.log 2 U+1:ℕ)*E := by
  have empty {x : ℕ} (hx : x ≤ b) : blk H χ g r Dm D S b x=0 := by
    funext j; simp [blk,Finset.Ioc_eq_empty_of_le hx]
  have hi (n x : ℕ) (hx : x ≤ U) (hn : x ≤ 2^n*b) :
      Summable (blk H χ g r Dm D S b x) ∧ ‖∑' j, blk H χ g r Dm D S b x j‖ ≤ (n:ℝ)*E := by
    induction n generalizing x with
    | zero =>
      rw [empty (by simpa using hn)]
      exact ⟨summable_zero,by simp⟩
    | succ n ih =>
      let a := 2^n*b
      by_cases hh : x ≤ a
      · obtain ⟨hs,hh'⟩ := ih x hx hh
        exact ⟨hs,hh'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hE)⟩
      have hax := lt_of_not_ge hh
      have hba : b ≤ a := by
        dsimp [a]; exact Nat.le_mul_of_pos_left b (by positivity)
      have hxn : x ≤ 2*a := by simpa only [a,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hn
      obtain ⟨ha,ha'⟩ := ih a (hax.le.trans hx) le_rfl
      obtain ⟨hc,hc'⟩ := he a x hba hax hx hxn
      have hf := (ha.hasSum.add hc.hasSum).congr_fun
        (fun j => add_blk H χ g r Dm D S hba hax.le j)
      exact ⟨hf.summable,hf.tsum_eq ▸ (norm_add_le ..).trans ((add_le_add ha' hc').trans_eq
        (by push_cast; ring))⟩
  exact hi (Nat.log 2 U+1) U le_rfl ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) U).le.trans
    (Nat.le_mul_of_pos_right _ hb))

theorem natLog_le {n : ℕ} {T : ℝ} (hT : 1 ≤ T) (hn : (n:ℝ) ≤ T) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log T := by
  have hL := Real.log_nonneg hT
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp; linarith
  have hv : (2:ℝ)^(Nat.log 2 n) ≤ T :=
    (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne').trans hn
  have hl := Real.log_le_log (by positivity) hv
  rw [Real.log_pow] at hl
  have ht := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))
  linarith

theorem θ_le_one : θ ≤ 1 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

theorem θ_pos : 0 < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

theorem window (A B : ℕ) {H : ℝ → ℝ} (hH : Adm H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (g r Dm q : ℕ) (χ : DirichletCharacter ℂ q) (S : ℝ) (b₀ : ℕ),
      1 ≤ g → (g:ℝ) ≤ T → 1 ≤ Dm → (Dm:ℝ) ≤ T → 0 < q → (q:ℝ) ≤ Real.log T ^ A → χ ≠ 1 →
      ⌊T ^ (1/20000000 : ℝ)⌋₊ ≤ b₀ → (⌊T ^ θ⌋₊ : ℝ) ≤ S → S ≤ T ^ 2 →
      Summable (blk H χ g r Dm (Real.log T) S b₀ ⌊T ^ θ⌋₊) ∧
        ‖∑' j, blk H χ g r Dm (Real.log T) S b₀ ⌊T ^ θ⌋₊ j‖ ≤ K * S / Real.log T ^ (B+1) := by
  let P := A+B+8
  have hP : 0 < P := by dsimp [P]; omega
  obtain ⟨C,X₀,hC,hX₀,hdy⟩ := taper_series P hP H hH
  let κ : ℝ := 40000000
  have hκ : 1 ≤ κ := by norm_num [κ]
  let K₀ := 324*κ^P*C
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨3*K₀,by positivity,?_⟩
  filter_upwards [Filter.eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (κ^P) (2*κ^2)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40000000)).eventually_ge_atTop (max X₀ 2)]
    with T hT₁ hbig hx
  intro g r Dm q χ S b₀ hg hgT hDm hDmT hq hqL hχ hb₀ hUS hST
  let L := Real.log T
  let U := ⌊T ^ θ⌋₊
  have hT₀ : 0 < T := by linarith
  have hκP : κ^P ≤ L := (le_max_left _ _).trans hbig
  have hκ2 : 2*κ^2 ≤ L := (le_max_right _ _).trans hbig
  have hL : 1 ≤ L := (one_le_pow₀ hκ).trans hκP
  have hL₀ : 0 < L := by linarith
  have hX₀T : X₀ ≤ T^(1/40000000:ℝ) := (le_max_left _ _).trans hx
  have h2T : 2 ≤ T^(1/40000000:ℝ) := (le_max_right _ _).trans hx
  have hU : (U:ℝ) ≤ T^θ := Nat.floor_le (Real.rpow_nonneg hT₀.le _)
  have hθT : T^θ ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT₁.le θ_le_one).trans_eq (Real.rpow_one T)
  have hUT := hU.trans hθT
  have hbs : T^(1/40000000:ℝ) ≤ (b₀:ℝ) := by
    have he : T^(1/40000000:ℝ)*T^(1/40000000:ℝ)=T^(1/20000000:ℝ) := by
      rw [← Real.rpow_add hT₀]; norm_num
    have hf := Nat.lt_floor_add_one (T^(1/20000000:ℝ))
    have hfb : (⌊T^(1/20000000:ℝ)⌋₊:ℝ) ≤ b₀ := by exact_mod_cast hb₀
    nlinarith only [he,h2T,hf,hfb,
      mul_nonneg (by linarith : 0 ≤ T^(1/40000000:ℝ)-1) (by linarith : 0 ≤ T^(1/40000000:ℝ)-2)]
  have hb : 0 < b₀ := by exact_mod_cast (show (0:ℝ) < b₀ by linarith)
  have hJ : ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*L := by
    have := natLog_le hT₁.le hUT
    push_cast; dsimp [L]; linarith
  have hDmlog : (Nat.log 2 Dm : ℝ) ≤ 2*L := natLog_le hT₁.le hDmT
  let E := K₀*S/L^(B+2)
  have hS : 0 < S := by
    have : (1:ℝ) ≤ U := by
      have h1 : (1:ℝ) ≤ T^θ := Real.one_le_rpow hT₁.le θ_pos.le
      exact_mod_cast Nat.one_le_floor_iff _ |>.mpr h1
    linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlocal (a u : ℕ) (hba : b₀ ≤ a) (hau : a < u) (hu : u ≤ U) (hua : u ≤ 2*a) :
      Summable (blk H χ g r Dm L S a u) ∧ ‖∑' j, blk H χ g r Dm L S a u j‖ ≤ E := by
    have hax : T^(1/40000000:ℝ) ≤ (a:ℝ) := hbs.trans (by exact_mod_cast hba)
    have ha₀ : (0:ℝ) < a := (Real.rpow_pos_of_pos hT₀ _).trans_le hax
    have ha₁ : (1:ℝ) ≤ a := by linarith
    have hla := Real.log_le_log (Real.rpow_pos_of_pos hT₀ _) hax
    rw [Real.log_rpow hT₀] at hla
    have hl : L ≤ κ*Real.log a := by dsimp [L,κ]; linarith
    have hla₀ : 0 < Real.log a := by
      have : 0 < κ*Real.log a := by linarith
      exact pos_of_mul_pos_right this (by norm_num [κ])
    have hq' : (q:ℝ) ≤ Real.log a^P := by
      have he : L^A*κ^P ≤ L^P := (mul_le_mul_of_nonneg_left hκP (pow_nonneg hL₀.le A)).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ hL (by dsimp [P]; omega))
      have hpow := pow_le_pow_left₀ hL₀.le hl P
      rw [mul_pow] at hpow
      apply hqL.trans
      exact (le_of_mul_le_mul_right (he.trans (hpow.trans_eq (mul_comm ..))) (by positivity : 0 < κ^P))
    have hDm' : (Nat.log 2 Dm : ℝ) ≤ Real.log a^2 := by
      have h1 : 2*L*κ^2 ≤ L^2 := by nlinarith
      have h2 : L^2 ≤ κ^2*Real.log a^2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hL₀.le hl 2
      have h3 : 2*L ≤ Real.log a^2 := by
        have : 2*L*κ^2 ≤ Real.log a^2*κ^2 := by linarith
        exact le_of_mul_le_mul_right this (by positivity)
      linarith
    have hYu : 1 ≤ S/a := (one_le_div ha₀).mpr
      ((show (a:ℝ) ≤ U by exact_mod_cast hau.le.trans hu).trans hUS)
    have hlogu : Real.log u ≤ L := by
      have hu' : (u:ℝ) ≤ T := (show (u:ℝ) ≤ U by exact_mod_cast hu).trans hUT
      exact Real.log_le_log (by exact_mod_cast (hb.trans_le (hba.trans hau.le))) hu'
    have hd := hdy a (hX₀T.trans hax) q hq hq' χ hχ Dm hDm hDm' g r a u L (S/a) hg le_rfl hau
      (by exact_mod_cast hua) hL hlogu hYu
    have hcancel : (a:ℝ)*(S/a)=S := by field_simp
    rw [hcancel] at hd
    refine ⟨hd.1,(norm_tsum_le_tsum_norm hd.1.norm).trans (hd.2.trans ?_)⟩
    have hglog : 1+Real.log g ≤ 2*L := by
      have := Real.log_le_log (by exact_mod_cast hg) hgT; dsimp [L]; linarith
    have hylog : 1+Real.log (S/a) ≤ 3*L := by
      have hz := Real.log_le_log (div_pos hS ha₀) ((div_le_self hS.le ha₁).trans hST)
      rw [Real.log_pow] at hz; dsimp [L]; push_cast at hz; linarith
    have hden : L^(B+8) ≤ κ^P * (Real.log a)^P := by
      rw [← mul_pow]
      exact (pow_le_pow_right₀ hL (by dsimp [P]; omega)).trans (pow_le_pow_left₀ hL₀.le hl P)
    have hratio : S/Real.log a^P ≤ κ^P*S/L^(B+8) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hden hS.le
      nlinarith only [hh]
    calc
      _ ≤ C*(2*L)^2*(κ^P*S/L^(B+8))*(3*L)^4 := by
        rw [mul_div_assoc]
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity [Real.log_natCast_nonneg g]) hglog 2) hC.le)
          hratio (by positivity) (by positivity)) (pow_le_pow_left₀
            (by positivity [Real.log_nonneg hYu]) hylog 4)
          (by positivity) (by positivity)
      _ = E := by
        dsimp only [E,K₀]; rw [show B+8 = (B+2)+6 by ring, pow_add]; field_simp; ring
  obtain ⟨hsum,hwin⟩ := blocks H χ g r Dm L S hb hE hlocal
  refine ⟨hsum,hwin.trans ?_⟩
  calc ((Nat.log 2 U+1:ℕ):ℝ)*E ≤ 3*L*E := mul_le_mul_of_nonneg_right hJ hE
    _ = 3*K₀*S/L^(B+1) := by dsimp [E]; rw [pow_succ]; field_simp

theorem cofactor {p m a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime) (h : p * m = a * b) :
    (p = a ∧ m = b) ∨ (p = b ∧ m = a) := by
  have hdvd : p ∣ a * b := ⟨m, h.symm⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h1 | h1
  · have e := (Nat.prime_dvd_prime_iff_eq hp ha).mp h1
    subst e
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos h⟩
  · have e := (Nat.prime_dvd_prime_iff_eq hp hb).mp h1
    subst e
    exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (mul_comm _ _))⟩

theorem prime_of_mem_primeSet {T : ℝ} {p : ℕ} (hp : p ∈ primeSet θ T) : p.Prime :=
  (Finset.mem_filter.mp hp).2

theorem ycoef_mul {T : ℝ} {p ℓ : ℕ} (hp : p ∈ primeSet θ T) (hℓ : ℓ ∈ primeSet θ T) (hne : p ≠ ℓ) :
    p * ℓ ∈ pairSet T ∧ ycoef T (p * ℓ) = 2 * cU T p * cU T ℓ := by
  have pp := prime_of_mem_primeSet hp
  have pℓ := prime_of_mem_primeSet hℓ
  rcases lt_or_gt_of_ne hne with h | h
  · have hmem : p * ℓ ∈ pairSet T := mem_pairSet.mpr ⟨p, hp, ℓ, hℓ, h, rfl⟩
    obtain ⟨h1, h2⟩ := pair_minFac pp pℓ h
    refine ⟨hmem, ?_⟩
    unfold ycoef
    rw [if_pos hmem, h2, h1]
  · have e : p * ℓ = ℓ * p := mul_comm _ _
    have hmem : ℓ * p ∈ pairSet T := mem_pairSet.mpr ⟨ℓ, hℓ, p, hp, h, rfl⟩
    obtain ⟨h1, h2⟩ := pair_minFac pℓ pp h
    rw [e]
    refine ⟨hmem, ?_⟩
    unfold ycoef
    rw [if_pos hmem, h2, h1]
    ring

theorem mem_pairGt_mul {T : ℝ} {p ℓ : ℕ} (hp : p ∈ primeSet θ T) (hℓ : ℓ ∈ primeSet θ T) :
    p * ℓ ∈ pairGt T ↔ p ≠ ℓ ∧ T ^ βc < ((p * ℓ : ℕ) : ℝ) := by
  unfold pairGt
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hlt⟩
    refine ⟨?_, hlt⟩
    obtain ⟨a, ha, b, hb, hab, he⟩ := mem_pairSet.mp hmem
    rcases cofactor (prime_of_mem_primeSet hp) (prime_of_mem_primeSet ha)
      (prime_of_mem_primeSet hb) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
  · rintro ⟨hne, hlt⟩
    exact ⟨(ycoef_mul hp hℓ hne).1, hlt⟩

theorem θ_le_βc : θ ≤ βc := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

theorem rd_ylong_zero {T : ℝ} (hT : 1 ≤ T) {g d : ℕ} (hg0 : 0 < g) (hg : (g:ℝ) ≤ T ^ θ) (hdg : d ∣ g)
    (hd1 : d ≠ 1) (hdp : ¬ d.Prime) (R m : ℕ) : rd (ylong T) d R m = 0 := by
  unfold rd
  split_ifs with hc
  · unfold ylong
    rw [if_neg]
    intro hmem
    unfold pairGt at hmem
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hmem
    obtain ⟨a, ha, b, hb, hab, he⟩ := mem_pairSet.mp hmem
    have hℓ := Nat.minFac_prime hd1
    obtain ⟨d', hd'⟩ := Nat.minFac_dvd d
    have he' : d.minFac * (d' * m) = a * b := by rw [← mul_assoc, ← hd']; exact he
    have hprime : (d' * m).Prime := by
      rcases cofactor hℓ (prime_of_mem_primeSet ha) (prime_of_mem_primeSet hb) he' with
        ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2]; exact prime_of_mem_primeSet hb
      · rw [h2]; exact prime_of_mem_primeSet ha
    rcases Nat.prime_mul_iff.mp hprime with ⟨_, hm1⟩ | ⟨_, hd'1⟩
    · rw [hm1, mul_one] at hlt
      have hdle : (d:ℝ) ≤ g := by exact_mod_cast Nat.le_of_dvd hg0 hdg
      have hθβ : T ^ θ ≤ T ^ βc := Real.rpow_le_rpow_of_exponent_le hT θ_le_βc
      linarith
    · apply hdp
      rw [hd', hd'1, mul_one]
      exact hℓ
  · rfl

theorem rd_ylong_prime_supp {T : ℝ} {p : ℕ} (hp : p.Prime) (R m : ℕ) (hm : m ∉ primeSet θ T) :
    rd (ylong T) p R m = 0 := by
  unfold rd
  split_ifs with hc
  · unfold ylong
    rw [if_neg]
    intro hmem
    unfold pairGt at hmem
    obtain ⟨hmem, -⟩ := Finset.mem_filter.mp hmem
    obtain ⟨a, ha, b, hb, -, he⟩ := mem_pairSet.mp hmem
    rcases cofactor hp (prime_of_mem_primeSet ha) (prime_of_mem_primeSet hb) he with
      ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hm (h2 ▸ hb)
    · exact hm (h2 ▸ ha)
  · rfl

theorem rd_ylong_one_supp {T : ℝ} (Dm m : ℕ) (hm : m ∉ pairGt T) : rd (ylong T) 1 Dm m = 0 := by
  simp [rd, ylong, hm]

theorem sum_filter_primeTwist {T : ℝ} (lo Dm : ℕ) (w : ℕ → ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    ∑ n ∈ (Finset.Ioc lo ⌊T ^ θ⌋₊).filter (fun n => Nat.Coprime n Dm), w n • primeTwist ψ n =
      ∑ n ∈ primeSet θ T, if lo < n ∧ Nat.Coprime n Dm then
        (w n : ℂ) * ((Real.log n : ℂ) * ψ (n : ZMod q)) else 0 := by
  have h1 : ∀ n, w n • primeTwist ψ n =
      if n.Prime then (w n : ℂ) * ((Real.log n : ℂ) * ψ (n : ZMod q)) else 0 := by
    intro n; unfold primeTwist; split_ifs <;> simp [Complex.real_smul]
  simp_rw [h1]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, primeSet, Krange, Finset.mem_Icc, BHB.ymol]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨⟨h4.one_lt.le, h2⟩, h4⟩, h1, h3⟩
  · rintro ⟨⟨⟨h1, h2⟩, h4⟩, h5, h3⟩
    exact ⟨⟨⟨h5, h2⟩, h3⟩, h4⟩

theorem prime_case_sum {T : ℝ} (hT : 1 < T) {p R Dm : ℕ} (hp : p ∈ primeSet θ T) (hRD : Dm = R * p)
    (H : ℝ → ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) (S : ℝ) (j : ℕ) :
    ∑ m ∈ primeSet θ T, (rd (ylong T) p R m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
      ((2 * cU T p / Real.log T : ℝ) : ℂ) *
        ∑ n ∈ (Finset.Ioc ⌊T ^ βc / p⌋₊ ⌊T ^ θ⌋₊).filter (fun n => Nat.Coprime n Dm),
          (fU (Real.log n / Real.log T) * H ((j : ℝ) / S * n)) • primeTwist ψ n := by
  have pp := prime_of_mem_primeSet hp
  have hconv := sum_filter_primeTwist (T := T) ⌊T ^ βc / p⌋₊ Dm
    (fun n => fU (Real.log n / Real.log T) * H ((j : ℝ) / S * n)) ψ
  rw [hconv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have pm := prime_of_mem_primeSet hm
  have hL : 0 < Real.log T := Real.log_pos hT
  have hp0 : (0:ℝ) < p := by exact_mod_cast pp.pos
  have hlo : ⌊T ^ βc / p⌋₊ < m ↔ T ^ βc < ((p * m : ℕ) : ℝ) := by
    rw [Nat.floor_lt (div_nonneg (Real.rpow_nonneg (by linarith) _) hp0.le), div_lt_iff₀ hp0,
      Nat.cast_mul, mul_comm (m:ℝ)]
  have hcop : Nat.Coprime m Dm ↔ Nat.Coprime m R ∧ p ≠ m := by
    rw [hRD, Nat.coprime_mul_iff_right, Nat.coprime_primes pm pp]
    exact ⟨fun h => ⟨h.1, Ne.symm h.2⟩, fun h => ⟨h.1, Ne.symm h.2⟩⟩
  have hG := mem_pairGt_mul hp hm
  unfold rd ylong
  by_cases hc : ⌊T ^ βc / p⌋₊ < m ∧ Nat.Coprime m Dm
  · rw [if_pos hc]
    have hc' := hcop.mp hc.2
    rw [if_pos hc'.1, if_pos (hG.mpr ⟨hc'.2, hlo.mp hc.1⟩), (ycoef_mul hp hm hc'.2).2]
    simp only [cU, vcoef]
    have e : 1 / S * (j:ℝ) * m = j / S * m := by ring
    rw [e]
    push_cast
    field_simp
  · rw [if_neg hc, mul_zero]
    split_ifs with h1 h2
    · exfalso; apply hc
      exact ⟨hlo.mpr (hG.mp h2).2, hcop.mpr ⟨h1, (hG.mp h2).1⟩⟩
    · simp
    · simp

theorem one_case_sum {T : ℝ} (hT : 1 < T) (Dm : ℕ) (H : ℝ → ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q)
    {S : ℝ} (hS : 0 < S) (j : ℕ) :
    ∑ m ∈ pairGt T, (rd (ylong T) 1 Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
      ∑ p ∈ primeSet θ T, ((if Nat.Coprime p Dm then 2 * cU T p / Real.log T else 0 : ℝ) : ℂ) *
        ψ (p : ZMod q) *
        ∑ n ∈ (Finset.Ioc (max p ⌊T ^ βc / p⌋₊) ⌊T ^ θ⌋₊).filter (fun n => Nat.Coprime n Dm),
          (fU (Real.log n / Real.log T) * H ((j : ℝ) / (S / p) * n)) • primeTwist ψ n := by
  set G : ℕ → ℂ := fun m => (rd (ylong T) 1 Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ)
    with hGdef
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
      ↑((primeSet θ T ×ˢ primeSet θ T).filter (fun x => x.1 < x.2)) := by
    rintro ⟨a, b⟩ hx ⟨a', b'⟩ hx' he
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hx'
    dsimp only at hx hx' he
    rcases cofactor (prime_of_mem_primeSet hx.1.1) (prime_of_mem_primeSet hx'.1.1)
      (prime_of_mem_primeSet hx'.1.2) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · omega
  have hLHS : ∑ m ∈ pairGt T, G m = ∑ p ∈ primeSet θ T, ∑ n ∈ primeSet θ T,
      if p < n then (if T ^ βc < ((p * n : ℕ) : ℝ) then G (p * n) else 0) else 0 := by
    unfold pairGt
    rw [Finset.sum_filter]
    unfold pairSet
    rw [Finset.sum_image hinj, Finset.sum_filter, Finset.sum_product]
  rw [hLHS]
  apply Finset.sum_congr rfl
  intro p hp
  have pp := prime_of_mem_primeSet hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast pp.pos
  have hconv := sum_filter_primeTwist (T := T) (max p ⌊T ^ βc / p⌋₊) Dm
    (fun n => fU (Real.log n / Real.log T) * H ((j : ℝ) / (S / p) * n)) ψ
  rw [hconv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have pn := prime_of_mem_primeSet hn
  have hL : 0 < Real.log T := Real.log_pos hT
  have hlo : max p ⌊T ^ βc / p⌋₊ < n ↔ p < n ∧ T ^ βc < ((p * n : ℕ) : ℝ) := by
    rw [max_lt_iff, Nat.floor_lt (div_nonneg (Real.rpow_nonneg (by linarith) _) hp0.le),
      div_lt_iff₀ hp0, Nat.cast_mul, mul_comm (n:ℝ)]
  by_cases hc : p < n ∧ T ^ βc < ((p * n : ℕ) : ℝ) ∧ Nat.Coprime p Dm ∧ Nat.Coprime n Dm
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos ⟨hlo.mpr ⟨h1, h2⟩, h4⟩]
    simp only [hGdef]
    unfold rd ylong
    rw [one_mul, if_pos (Nat.coprime_mul_iff_left.mpr ⟨h3, h4⟩), if_pos ((mem_pairGt_mul hp hn).mpr ⟨h1.ne, h2⟩),
      (ycoef_mul hp hn h1.ne).2]
    simp only [cU, vcoef]
    have e : 1 / S * (j:ℝ) * ((p * n : ℕ) : ℝ) = j / (S / p) * n := by
      push_cast; field_simp
    rw [e, Nat.cast_mul, map_mul]
    push_cast
    field_simp
  · have hL0 : (if p < n then (if T ^ βc < ((p * n : ℕ) : ℝ) then G (p * n) else 0) else 0) = 0 := by
      split_ifs with h1 h2
      · simp only [hGdef]
        unfold rd
        rw [if_neg]
        · simp
        · intro hcop
          rw [Nat.coprime_mul_iff_left] at hcop
          exact hc ⟨h1, h2, hcop.1, hcop.2⟩
      · rfl
      · rfl
    rw [hL0]
    split_ifs with h3 h4
    · exact absurd ⟨(hlo.mp h4.1).1, (hlo.mp h4.1).2, h3, h4.2⟩ hc
    · simp
    · simp
    · simp

theorem TW0_dconv_fin {H : ℝ → ℝ} (hH : Adm H) {s t : ℕ} {B B' : ℝ} {u κ : ℕ → ℝ} (hu : DB s B u)
    (hκ : DB t B' κ) {c : ℝ} (hc : 0 < c) {q : ℕ} (ψ : DirichletCharacter ℂ q) (F : Finset ℕ)
    (hF : ∀ m ∉ F, u m = 0) :
    TW0 H (dconv u κ) c ψ = ∑' j : ℕ, (κ j : ℂ) * ψ (j : ZMod q) *
      ∑ m ∈ F, (u m : ℂ) * ψ (m : ZMod q) * (H (c * j * m) : ℂ) := by
  rw [dconv_comm]
  obtain ⟨hs, he⟩ := TW0_dconv hH hκ hu hc ψ
  rw [he]
  let f := fun (v : ℕ × ℕ) => (κ v.1 : ℂ) * (u v.2 : ℂ) * ψ (v.1 : ZMod q) * ψ (v.2 : ZMod q) *
    (H (c * v.1 * v.2) : ℂ)
  have hf : Summable f := by
    apply Summable.of_norm_bounded hs
    intro v
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul (ψ.norm_le_one (v.1 : ZMod q)) (ψ.norm_le_one (v.2 : ZMod q))
      (norm_nonneg _) zero_le_one
    calc _ = (|κ v.1| * |u v.2| * |H (c * v.1 * v.2)|) *
          (‖ψ (v.1 : ZMod q)‖ * ‖ψ (v.2 : ZMod q)‖) := by ring
      _ ≤ _ := by apply mul_le_of_le_one_right (by positivity); simpa using h
  change (∑' v, f v) = _
  rw [hf.tsum_prod]
  apply tsum_congr
  intro j
  rw [tsum_eq_sum (s := F) (fun m hm => by simp [f, hF m hm]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [f]
  ring

theorem mem_primeSet_le {T : ℝ} {p : ℕ} (hp : p ∈ primeSet θ T) : 1 ≤ p ∧ (p : ℝ) ≤ T ^ θ := by
  have h := (Finset.mem_filter.mp hp).1
  simp only [Krange, Finset.mem_Icc, BHB.ymol] at h
  have hT : 0 < T ^ θ ∨ T ^ θ ≤ 0 := lt_or_ge 0 (T ^ θ)
  refine ⟨h.1, ?_⟩
  rcases hT with hT | hT
  · exact (Nat.le_floor_iff hT.le).mp h.2
  · have : ⌊T ^ θ⌋₊ = 0 := Nat.floor_of_nonpos hT
    omega

theorem cU_abs_le {T : ℝ} (hT : 1 < T) {p : ℕ} (hp1 : 1 ≤ p) (hpT : (p : ℝ) ≤ T) : |cU T p| ≤ 1 := by
  have hL := Real.log_pos hT
  have hx0 : 0 ≤ Real.log p / Real.log T :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hL.le
  have hx1 : Real.log p / Real.log T ≤ 1 :=
    (div_le_one hL).mpr (Real.log_le_log (by exact_mod_cast hp1) hpT)
  simp only [cU, vcoef]
  rw [abs_mul, abs_of_nonneg hx0]
  exact (mul_le_mul hx1 (fU_abs_le hx0 hx1) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem sum_primeSet_inv_le {T : ℝ} (hT : 1 < T) :
    ∑ p ∈ primeSet θ T, (1 : ℝ) / p ≤ 1 + Real.log T := by
  have h1 : ∑ p ∈ primeSet θ T, (1 : ℝ) / p ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, (1 : ℝ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  refine h1.trans ((sum_Icc_one_div_le_one_add_log _).trans ?_)
  have hT0 : 0 < T := by linarith
  have hθT : T ^ θ ≤ T := (Real.rpow_le_rpow_of_exponent_le hT.le θ_le_one).trans_eq (Real.rpow_one T)
  rcases Nat.eq_zero_or_pos ⌊T ^ θ⌋₊ with h0 | hpos
  · rw [h0]; simp; exact (Real.log_pos hT).le
  · have := Real.log_le_log (by exact_mod_cast hpos)
      ((Nat.floor_le (Real.rpow_nonneg hT0.le _)).trans hθT)
    linarith

theorem βc_eq : (1/20000000 : ℝ) + θ = βc := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

theorem floor_le_lo {T : ℝ} (hT : 0 < T) {x : ℝ} (hx : 0 < x) (hxT : x ≤ T ^ θ) :
    ⌊T ^ (1/20000000 : ℝ)⌋₊ ≤ ⌊T ^ βc / x⌋₊ := by
  apply Nat.floor_le_floor
  rw [le_div_iff₀ hx]
  calc T ^ (1/20000000 : ℝ) * x ≤ T ^ (1/20000000 : ℝ) * T ^ θ :=
        mul_le_mul_of_nonneg_left hxT (Real.rpow_nonneg hT.le _)
    _ = T ^ βc := by rw [← Real.rpow_add hT, βc_eq]

end L3

theorem scu_long {H : ℝ → ℝ} (hH : BHB.Arith.Adm H) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
      BHB.Arith.SCU θ H T A (BHB.Arith.dconv (ylong T) BHB.MT.kap2) (C / Real.log T ^ B) := by
  open BHB.Arith in
  obtain ⟨K, hK, hwin⟩ := L3.window A B hH
  obtain ⟨By, -, hyDB⟩ := ylong_DB
  refine ⟨16 * K, by positivity, ?_⟩
  have h2θ : (0:ℝ) < 1 - 2 * θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  filter_upwards [hwin, Filter.eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop h2θ).eventually_ge_atTop (2 * π)] with T hW hT₁ hL1 hT2θ
  intro g r q ψ hg hr hq hqA hcap hψ
  have hT₀ : 0 < T := by linarith
  have hχ : ψ ≠ 1 := BHB.Arith.SC9.primitive_ne_one hq hψ
  rw [Real.rpow_natCast] at hqA
  set L := Real.log T with hLdef
  have hL0 : 0 < L := by linarith
  have hθT : T ^ θ ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT₁.le L3.θ_le_one).trans_eq (Real.rpow_one T)
  have hgrq₁ : g ≤ g * r * q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hgθ : (g:ℝ) ≤ T ^ θ := (show (g:ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast hgrq₁).trans hcap
  have hgT : (g:ℝ) ≤ T := hgθ.trans hθT
  have hrgT : ((r*g:ℕ):ℝ) ≤ T := by
    have h : r * g ≤ g * r * q := by
      rw [mul_comm r g]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (show ((r*g:ℕ):ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h).trans (hcap.trans hθT)
  have hqr : (q:ℝ)*r ≤ T := by
    have h : q * r ≤ g * r * q := by
      simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.le_mul_of_pos_left (q*r) hg
    exact (show (q:ℝ)*r ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h).trans (hcap.trans hθT)
  have hq₀ : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  have hqr₁ : (1:ℝ) ≤ (q:ℝ)*r := by exact_mod_cast Nat.mul_pos (by omega : 0 < q) hr
  set S := (q:ℝ)*r*T/(2*π) with hSdef
  have hS : 0 < S := by positivity
  have hS₁ : S ≤ (q:ℝ)*r*T := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  have hS₂ : S ≤ T^2 := hS₁.trans (by nlinarith [mul_le_mul_of_nonneg_right hqr hT₀.le])
  have hTS : T/(2*π) ≤ S :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left hT₀.le hqr₁) (by positivity)
  have h2θle : T^θ * T^θ ≤ T/(2*π) := by
    rw [← Real.rpow_add hT₀, le_div_iff₀ (by positivity)]
    have he : T^(θ+θ) * T^(1-2*θ) = T := by
      rw [← Real.rpow_add hT₀, show θ+θ+(1-2*θ) = 1 by ring, Real.rpow_one]
    calc T^(θ+θ) * (2*π) ≤ T^(θ+θ) * T^(1-2*θ) :=
          mul_le_mul_of_nonneg_left hT2θ (Real.rpow_nonneg hT₀.le _)
      _ = T := he
  have hU : (⌊T^θ⌋₊ : ℝ) ≤ T^θ := Nat.floor_le (Real.rpow_nonneg hT₀.le _)
  have hpS (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ T^θ) : (⌊T^θ⌋₊:ℝ) * p ≤ S :=
    (mul_le_mul hU hp hp0 (Real.rpow_nonneg hT₀.le _)).trans (h2θle.trans hTS)
  have hc1 : 2 * π / ((q:ℝ) * r * T) = 1 / S := by rw [hSdef]; field_simp
  rw [hc1, rd_dconv (ylong T) BHB.MT.kap2 hg r]
  have hDB : ∀ d ∈ g.divisors, ∃ (s : ℕ) (B : ℝ),
      DB s B (dconv (rd (ylong T) d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r)) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) hd1
    exact BHB.Arith.SC9.exists_DB_dconv (BHB.Arith.SC9.exists_DB_rd ⟨2, By, hyDB T hT₁⟩ hd1 _)
      ⟨2, _, HighPrime.reduced_kap2_DB hgd r⟩
  rw [TW0_sum hH g.divisors _ hDB (by positivity) ψ]
  set E₁ := 4 * K * S / L^(B+1) with hE₁
  set E₂ := 2 * K * S / L^(B+2) with hE₂
  have hE₂0 : 0 ≤ E₂ := by positivity
  have hbound : ∀ d ∈ g.divisors,
      ‖TW0 H (dconv (rd (ylong T) d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r)) (1/S) ψ‖ ≤
        (if d = 1 then E₁ else 0) + (if d.Prime then E₂ else 0) := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    by_cases hd1' : d = 1
    ·
      subst hd1'
      rw [if_pos rfl, if_neg Nat.not_prime_one, add_zero, Nat.div_one]
      obtain ⟨s₁, B₁, hu⟩ := BHB.Arith.SC9.exists_DB_rd ⟨2, By, hyDB T hT₁⟩ (le_refl 1) (r*g)
      have hκ := HighPrime.reduced_kap2_DB hg r
      rw [L3.TW0_dconv_fin hH hu hκ (by positivity : (0:ℝ) < 1/S) ψ (pairGt T)
        (fun m hm => L3.rd_ylong_one_supp _ m hm)]
      let a : ℕ → ℂ := fun p =>
        ((if Nat.Coprime p (r*g) then 2 * cU T p / L else 0 : ℝ) : ℂ) * ψ (p : ZMod q)
      let lo : ℕ → ℕ := fun p => max p ⌊T ^ βc / p⌋₊
      have hwinp : ∀ p ∈ primeSet θ T,
          Summable (L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊) ∧
          ‖∑' j, L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j‖ ≤ K * (S/p) / L^(B+1) := by
        intro p hp
        obtain ⟨hp1, hpθ⟩ := L3.mem_primeSet_le hp
        have hp0 : (0:ℝ) < p := by exact_mod_cast hp1
        exact hW g r (r*g) q ψ (S/p) (lo p) hg hgT (Nat.mul_pos hr hg) hrgT (by omega) hqA hχ
          (le_max_of_le_right (L3.floor_le_lo hT₀ hp0 hpθ))
          ((le_div_iff₀ hp0).mpr (hpS p hp0.le hpθ))
          ((div_le_self hS.le (by exact_mod_cast hp1)).trans hS₂)
      have hrw : ∀ j : ℕ, (rd BHB.MT.kap2 g r j : ℂ) * ψ (j : ZMod q) *
          ∑ m ∈ pairGt T, (rd (ylong T) 1 (r*g) m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
          ∑ p ∈ primeSet θ T, a p * L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j := by
        intro j
        rw [L3.one_case_sum hT₁ (r*g) H ψ hS j, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        simp only [a, lo, L3.blk]
        ring
      rw [tsum_congr hrw, Summable.tsum_finsetSum (fun p hp => (hwinp p hp).1.mul_left (a p))]
      simp_rw [tsum_mul_left]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ p ∈ primeSet θ T,
          ‖a p * ∑' j, L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j‖ ≤
            2 * K * S / L^(B+2) * (1 / p) := by
        intro p hp
        obtain ⟨hp1, hpθ⟩ := L3.mem_primeSet_le hp
        have hp0 : (0:ℝ) < p := by exact_mod_cast hp1
        have ha : ‖a p‖ ≤ 2 / L := by
          simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hψp := ψ.norm_le_one (p : ZMod q)
          have hα : |(if Nat.Coprime p (r*g) then 2 * cU T p / L else 0 : ℝ)| ≤ 2 / L := by
            split_ifs
            · rw [abs_div, abs_mul, abs_of_pos hL0, abs_two]
              exact div_le_div_of_nonneg_right (by
                linarith [L3.cU_abs_le hT₁ hp1 (hpθ.trans hθT)]) hL0.le
            · simp; positivity
          exact (mul_le_mul hα hψp (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
        rw [norm_mul]
        calc ‖a p‖ * ‖∑' j, L3.blk H ψ g r (r*g) L (S/p) (lo p) ⌊T^θ⌋₊ j‖
            ≤ 2 / L * (K * (S/p) / L^(B+1)) :=
              mul_le_mul ha (hwinp p hp).2 (norm_nonneg _) (by positivity)
          _ = 2 * K * S / L^(B+2) * (1 / p) := by field_simp; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      calc 2 * K * S / L^(B+2) * ∑ p ∈ primeSet θ T, (1:ℝ) / p
          ≤ 2 * K * S / L^(B+2) * (2 * L) :=
            mul_le_mul_of_nonneg_left ((L3.sum_primeSet_inv_le hT₁).trans (by linarith))
              (by positivity)
        _ = E₁ := by rw [hE₁, pow_succ]; field_simp; ring
    by_cases hdp : d.Prime
    ·
      rw [if_neg hd1', if_pos hdp, zero_add]
      have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) hd1
      obtain ⟨s₁, B₁, hu⟩ := BHB.Arith.SC9.exists_DB_rd ⟨2, By, hyDB T hT₁⟩ hd1 (r*(g/d))
      have hκ := HighPrime.reduced_kap2_DB hgd r
      have hdθ : (d:ℝ) ≤ T ^ θ := (show (d:ℝ) ≤ g by exact_mod_cast Nat.le_of_dvd hg hdg).trans hgθ
      have hdS : d ∈ primeSet θ T := by
        refine Finset.mem_filter.mpr ⟨?_, hdp⟩
        simp only [Krange, Finset.mem_Icc, BHB.ymol]
        exact ⟨hd1, Nat.le_floor hdθ⟩
      have hRD : r * g = r * (g / d) * d := by rw [mul_assoc, Nat.div_mul_cancel hdg]
      rw [L3.TW0_dconv_fin hH hu hκ (by positivity : (0:ℝ) < 1/S) ψ (primeSet θ T)
        (fun m hm => L3.rd_ylong_prime_supp hdp _ m hm)]
      have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
      have hwd := hW (g/d) r (r*g) q ψ S ⌊T ^ βc / d⌋₊ hgd
        ((show ((g/d:ℕ):ℝ) ≤ g by exact_mod_cast Nat.div_le_self g d).trans hgT)
        (Nat.mul_pos hr hg) hrgT (by omega) hqA hχ (L3.floor_le_lo hT₀ hd0 hdθ)
        ((le_of_eq (mul_one _).symm).trans (hpS 1 zero_le_one (Real.one_le_rpow hT₁.le L3.θ_pos.le))) hS₂
      have hrw : ∀ j : ℕ, (rd BHB.MT.kap2 (g/d) r j : ℂ) * ψ (j : ZMod q) *
          ∑ m ∈ primeSet θ T, (rd (ylong T) d (r*(g/d)) m : ℂ) * ψ (m : ZMod q) *
            (H (1 / S * j * m) : ℂ) =
          ((2 * cU T d / L : ℝ) : ℂ) * L3.blk H ψ (g/d) r (r*g) L S ⌊T ^ βc / d⌋₊ ⌊T^θ⌋₊ j := by
        intro j
        rw [L3.prime_case_sum hT₁ hdS hRD H ψ S j]
        simp only [L3.blk]
        ring
      rw [tsum_congr hrw, tsum_mul_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hβ : |2 * cU T d / L| ≤ 2 / L := by
        rw [abs_div, abs_mul, abs_of_pos hL0, abs_two]
        exact div_le_div_of_nonneg_right (by
          linarith [L3.cU_abs_le hT₁ hd1 (hdθ.trans hθT)]) hL0.le
      calc |2 * cU T d / L| * ‖∑' j, L3.blk H ψ (g/d) r (r*g) L S ⌊T ^ βc / d⌋₊ ⌊T^θ⌋₊ j‖
          ≤ 2 / L * (K * S / L^(B+1)) := mul_le_mul hβ hwd.2 (norm_nonneg _) (by positivity)
        _ = E₂ := by rw [hE₂]; field_simp; ring
    ·
      rw [if_neg hd1', if_neg hdp, add_zero]
      have hz : rd (ylong T) d (r*(g/d)) = fun _ => 0 :=
        funext (L3.rd_ylong_zero hT₁.le hg hgθ hdg hd1' hdp _)
      rw [hz]
      simp [TW0, dconv]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hbound).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Nat.one_mem_divisors.mpr (by omega)),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((g.divisors.filter Nat.Prime).card : ℝ) ≤ 2 * L := by
    have h1 : (g.divisors.filter Nat.Prime).card ≤ g.primeFactors.card :=
      Finset.card_le_card (fun p hp => by
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hp2, Nat.dvd_of_mem_divisors hp1, by omega⟩)
    have h2 := L3.card_primeFactors_le_log g
    exact (show ((g.divisors.filter Nat.Prime).card : ℝ) ≤ Nat.log 2 g by
      exact_mod_cast h1.trans h2).trans (L3.natLog_le hT₁.le hgT)
  have hw : 1 ≤ BHB.Arith.wt g r := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (BHB.Arith.one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hg)))
    (one_le_pow₀ (BHB.Arith.one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hr)))
  calc E₁ + ((g.divisors.filter Nat.Prime).card : ℝ) * E₂ ≤ E₁ + 2 * L * E₂ := by gcongr
    _ = 8 * K * S / L^(B+1) := by rw [hE₁, hE₂]; field_simp; ring
    _ ≤ 8 * K * ((q:ℝ)*r*T) / L^B := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : L^B ≤ L^(B+1) := pow_le_pow_right₀ hL1 (Nat.le_succ B)
        have h2 : S * L^B ≤ ((q:ℝ)*r*T) * L^(B+1) := mul_le_mul hS₁ h1 (by positivity) (by positivity)
        nlinarith [h2, hK]
    _ ≤ _ := by
        rw [show 16 * K / L^B * BHB.Arith.wt g r * ((q:ℝ)*r*T) =
          (8 * K * ((q:ℝ)*r*T) / L^B) * (2 * BHB.Arith.wt g r) by ring]
        exact le_mul_of_one_le_right (by positivity) (by linarith)

end D9
end
end Src_D9_Long_SmallCond

section Src_D9_Long_Dev

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace LongDevAux

open BHB.Arith

def a1 (T : ℝ) : ℕ → ℝ := dconv (ylong T) BHB.MT.kap2

def zk (T : ℝ) (k n : ℕ) : ℝ := ylong T n * (Real.log n - Real.log k)

def lgf (M : ℕ) : ℝ := Real.log M

def a2 (T : ℝ) (k : ℕ) : ℕ → ℝ := dconv (zk T k) lgf

def Jk (w : Weight) (T : ℝ) (k n : ℕ) : ℂ :=
  (∑' M : ℕ, (lgf M : ℂ) * wtwo w.h T (((M * n : ℕ) : ℝ) / k)) -
    ∑' M : ℕ, (lgf M : ℂ) * wmean w.h T (((M * n : ℕ) : ℝ) / k) (rmean k (M * n))

theorem dconv_eq_sum_S (S : Finset ℕ) (z G : ℕ → ℝ) (hz : ∀ n, n ∉ S → z n = 0)
    (hG : G 0 = 0) (u : ℕ) :
    dconv z G u = ∑ n ∈ S, if n ∣ u then z n * G (u / n) else 0 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [dconv_zero_right]
    symm
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [if_pos (dvd_zero n), Nat.zero_div, hG, mul_zero]
  · rw [Asm.dconv_eq_sum_divisors', ← Finset.sum_filter]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      rw [Finset.mem_filter] at hn
      exact Nat.mem_divisors.mpr ⟨hn.2, hu.ne'⟩
    · intro d hd hnot
      rw [hz d ?_, zero_mul]
      intro hS'
      exact hnot (Finset.mem_filter.mpr ⟨hS', Nat.dvd_of_mem_divisors hd⟩)

theorem pairGt_pos {T : ℝ} : ∀ n ∈ pairGt T, 0 < n :=
  fun _ hn => (LargeCondAux.pairSet_bounds (Finset.mem_filter.mp hn).1).1

theorem ylong_off {T : ℝ} : ∀ n, n ∉ pairGt T → ylong T n = 0 :=
  fun n hn => by unfold ylong; rw [if_neg hn]

theorem AV_split {T : ℝ} {k : ℕ} (hk : 0 < k) (u : ℕ) :
    longData.AV T k u = a1 T u + a2 T k u := by
  have hz2 : ∀ n, n ∉ pairGt T → zk T k n = 0 := fun n hn => by
    unfold zk; rw [ylong_off n hn, zero_mul]
  rw [a1, a2, dconv_eq_sum_S _ _ _ ylong_off (by simp [BHB.MT.kap2]) u,
    dconv_eq_sum_S _ _ _ hz2 (by simp [lgf]) u, ← Finset.sum_add_distrib]
  show (∑ n ∈ pairGt T, if n ∣ u then longData.v T n * acoefV k n (u / n) else 0) = _
  refine Finset.sum_congr rfl fun n hn => ?_
  have hv : longData.v T n = ylong T n := rfl
  split_ifs with hnu
  · rw [hv, LowBand.PerKAux.acoefV_eq hk (pairGt_pos n hn)]
    unfold zk lgf
    ring
  · simp

theorem DB_lgf : DB 2 1 lgf := by
  refine LowBand.ArithAux.DB_congr (DB_lg (i := 1) (by norm_num)) fun n => ?_
  unfold lg lgf
  split_ifs with hn <;> simp [hn]

theorem DB_zk {T : ℝ} (hT : 1 < T) {k : ℕ} : DB 1 (2 * (1 + Real.log k)) (zk T k) := by
  intro n
  have hlk := Real.log_natCast_nonneg k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : zk T k 0 = 0 := by
      unfold zk; rw [LargeCondAux.ylong_zero T (by linarith), zero_mul]
    rw [h0, abs_zero, dtau_zero_right, mul_zero]
  · rw [dtau_one hn.ne', mul_one, pow_one]
    have hy := LargeCondAux.abs_ylong_le hT n
    have hln := Real.log_natCast_nonneg n
    have hd : |Real.log n - Real.log k| ≤ Real.log n + Real.log k := by
      rw [abs_le]; constructor <;> linarith
    unfold zk
    rw [abs_mul]
    calc |ylong T n| * |Real.log n - Real.log k| ≤ 2 * (Real.log n + Real.log k) :=
          mul_le_mul hy hd (abs_nonneg _) (by norm_num)
      _ ≤ 2 * (1 + Real.log k) * (1 + Real.log n) := by nlinarith

theorem DB_kap2 : DB 2 1 BHB.MT.kap2 := by
  have hr : rd BHB.MT.kap2 1 1 = BHB.MT.kap2 := by funext m; simp [rd]
  simpa [hr] using HighPrime.reduced_kap2_DB (g := 1) (by decide) 1

theorem reindex_S {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (z G : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) {B : ℝ}
    (hB : 0 ≤ B) (hG : DB s B G) {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u : ℝ) / (k * T)) ^ 2) :
    ∑ n ∈ S, (z n : ℂ) * ∑' M : ℕ, (G M : ℂ) * W (M * n) =
      ∑' u : ℕ, ((∑ n ∈ S, if n ∣ u then z n * G (u / n) else 0 : ℝ) : ℂ) * W u := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : ∀ n ∈ S, Summable fun u : ℕ => (Asm.shiftSeq n G u : ℂ) * W u := by
    intro n hn
    have hDB := Asm.DB_shiftSeq hs hB hG (hS n hn)
    have hc : (0 : ℝ) < 1 / (k * T) := by positivity
    refine Summable.of_norm_bounded ((hDB.summable_decay hc).mul_left CW) fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hW u
    have e : (u : ℝ) / (k * T) = 1 / (k * T) * u := by ring
    rw [e] at h1
    calc |Asm.shiftSeq n G u| * ‖W u‖
        ≤ |Asm.shiftSeq n G u| * (CW / (1 + 1 / (k * T) * u) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = CW * (|Asm.shiftSeq n G u| / (1 + 1 / (k * T) * u) ^ 2) := by ring
  calc ∑ n ∈ S, (z n : ℂ) * ∑' M : ℕ, (G M : ℂ) * W (M * n)
      = ∑ n ∈ S, ∑' u : ℕ, (z n : ℂ) * ((Asm.shiftSeq n G u : ℂ) * W u) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Asm.tsum_shiftSeq (hS n hn) G W, tsum_mul_left]
    _ = ∑' u : ℕ, ∑ n ∈ S, (z n : ℂ) * ((Asm.shiftSeq n G u : ℂ) * W u) :=
        (Summable.tsum_finsetSum fun n hn => (hsum n hn).mul_left _).symm
    _ = _ := by
        refine tsum_congr fun u => ?_
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold Asm.shiftSeq
        split_ifs <;> push_cast <;> ring

theorem inner_eq (w : Weight) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) :
    (∑' u : ℕ, (longData.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
      - ∑' u : ℕ, (longData.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)) =
    (Dev w.h T (a1 T) k 1 + Dev w.h T (a1 T) k (-1)) +
      ∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n := by
  have hT0 : 0 < T := by linarith
  have hlk := Real.log_natCast_nonneg k
  have h1 : DB (2 + 2) (2 * 1) (a1 T) :=
    (LargeCondAux.ylong_DB_two hT).dconv DB_kap2 (by norm_num) (by norm_num)
  have h2' : DB (1 + 2) (2 * (1 + Real.log k) * 1) (a2 T k) :=
    (DB_zk hT).dconv DB_lgf (by positivity) (by norm_num)
  have h2 : DB (2 + 2) (2 * (1 + Real.log k) * 1) (a2 T k) :=
    h2'.mono (by norm_num) le_rfl (by positivity)
  have hAV : longData.AV T k = fun u => a1 T u + a2 T k u := funext (AV_split hk)
  have hDB : DB (2 + 2) (2 * 1 + 2 * (1 + Real.log k) * 1) (longData.AV T k) := by
    rw [hAV]; exact h1.add h2
  rw [Asm.tsum_wtwo_sub_tsum_wmean w hDB hk hT0, hAV, Asm.Dev_add w h1 h2 hk hT0 (Or.inl rfl),
    Asm.Dev_add w h1 h2 hk hT0 (Or.inr rfl)]
  have h3 := Asm.tsum_wtwo_sub_tsum_wmean w h2 hk hT0
  obtain ⟨C1, hW1⟩ := LowBand.ArithAux.wtwo_decay w hT0 hk
  obtain ⟨C2, hW2⟩ := LowBand.ArithAux.wmean_decay w hT0 hk
  have hS : ∀ n ∈ pairGt T, 1 ≤ n := pairGt_pos
  have hr1 := reindex_S hS (zk T k) lgf (by norm_num) zero_le_one DB_lgf hk hT0
    (fun u : ℕ => wtwo w.h T ((u : ℝ) / k)) hW1
  have hr2 := reindex_S hS (zk T k) lgf (by norm_num) zero_le_one DB_lgf hk hT0
    (fun u : ℕ => wmean w.h T ((u : ℝ) / k) (rmean k u)) hW2
  have hz2 : ∀ n, n ∉ pairGt T → zk T k n = 0 := fun n hn => by
    unfold zk; rw [ylong_off n hn, zero_mul]
  have ha2 : ∀ u, (∑ n ∈ pairGt T, if n ∣ u then zk T k n * lgf (u / n) else 0) = a2 T k u :=
    fun u => (dconv_eq_sum_S _ _ _ hz2 (by simp [lgf]) u).symm
  simp only [ha2] at hr1 hr2
  have hlog : Dev w.h T (a2 T k) k 1 + Dev w.h T (a2 T k) k (-1) =
      ∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n := by
    rw [← h3, ← hr1, ← hr2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold Jk
    ring
  rw [← hlog]
  ring

theorem LinV_sub_MainV_eq (w : Weight) {T : ℝ} (hT : 1 < T) :
    longData.LinV w T - longData.MainV w T =
      ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
        (Dev w.h T (a1 T) k 1 + Dev w.h T (a1 T) k (-1)) +
      ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
        ∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n := by
  unfold GData.LinV GData.MainV
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (Asm.mem_Krange hk).1
  rw [← mul_sub, inner_eq w hT hk1, mul_add]

theorem dev_bound_long (w : Weight) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, DevSum w.h θ T (a1 T) s ≤ C * T := by
  have hH := adm_hside w hs
  have hθ0 : (0 : ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hθ1 : θ < 1 / 2 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  obtain ⟨M, T₀, j, hM, hdev⟩ := DevSum_le_of_SCU_LCU w hθ0 hθ1 hs
  obtain ⟨V, c, hV, hlarge⟩ := lcu_long hH
  let n := j + c + 1
  let A := 2 * n
  let B := 2 * A + j
  obtain ⟨U, hU, hsmall⟩ := scu_long hH A B
  have hε : 0 < eps θ := by unfold eps; linarith
  obtain ⟨T₁, _, hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε n
  refine ⟨M * (U + 2 * V), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T₀,
    eventually_ge_atTop T₁, hlarge, hsmall] with T he ht hT₁ hl hs'
  let L := Real.log T
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hL₀ : 0 < L := by linarith
  have ht' : 1 < T := (Real.log_pos_iff hT0.le).mp hL₀
  have hdb := (LargeCondAux.ylong_DB_two ht').dconv DB_kap2 (by norm_num) (by norm_num)
  have hA : 1 ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
  have he' := hdev T ht _ _ _ A (U / L ^ B) (V * L ^ c) hdb hA (by positivity) (by positivity) hs' hl
  apply he'.trans
  have hxp : L ^ (2 * (A : ℝ)) = L ^ (2 * A) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have hxn : L ^ (-((A : ℝ) / 2)) = (L ^ n)⁻¹ := by
    rw [Real.rpow_neg hL₀.le, show (A : ℝ) / 2 = n by dsimp [A]; push_cast; ring, Real.rpow_natCast]
  have he₁ : L ^ j * (U / L ^ B * L ^ (2 * A)) = U := by
    dsimp only [B]; rw [pow_add]; field_simp
  have he₂ : L ^ j * (V * L ^ c * (L ^ n)⁻¹) = V / L := by
    dsimp only [n]; rw [pow_succ, pow_add]; field_simp
  have he₃ : L ^ j * (V * L ^ c * (T ^ (-eps θ) * L)) = V * (T ^ (-eps θ) * L ^ n) := by
    dsimp only [n]; rw [pow_succ, pow_add]; ring
  change M * T * L ^ j * (U / L ^ B * L ^ (2 * (A : ℝ)) +
    V * L ^ c * (L ^ (-((A : ℝ) / 2)) + T ^ (-eps θ) * L)) ≤ _
  rw [hxp, hxn]
  calc
    _ = M * T * (L ^ j * (U / L ^ B * L ^ (2 * A)) + L ^ j * (V * L ^ c * (L ^ n)⁻¹) +
          L ^ j * (V * L ^ c * (T ^ (-eps θ) * L))) := by ring
    _ = M * T * (U + V / L + V * (T ^ (-eps θ) * L ^ n)) := by rw [he₁, he₂, he₃]
    _ ≤ M * T * (U + V + V) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (le_refl U) (div_le_self hV.le hL))
        (mul_le_of_le_one_right hV.le (hpow T hT₁))) (by positivity)
    _ = _ := by ring

theorem tsum_multiples {d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℝ) :
    ∑' M : ℕ, (if d ∣ M then f M else 0) = ∑' j : ℕ, f (j * d) := by
  have hinj : Function.Injective fun j : ℕ => j * d :=
    fun a b hab => Nat.eq_of_mul_eq_mul_right hd hab
  have hsupp : Function.support (fun M : ℕ => if d ∣ M then f M else 0)
      ⊆ Set.range fun j : ℕ => j * d := by
    intro M hM
    rw [Function.mem_support] at hM
    by_cases hdM : d ∣ M
    · obtain ⟨c, rfl⟩ := hdM
      exact ⟨c, Nat.mul_comm c d⟩
    · exact absurd (if_neg hdM) hM
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun j => ?_
  rw [if_pos (Dvd.intro_left j rfl)]

theorem R_bound (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, Squarefree K → K ≠ 1 → ∀ Y : ℝ,
    (K : ℝ) ≤ Y → |∑' M : ℕ, Real.log M * rmean K M * BHB.MT.Hsym w.h (M / Y)| ≤
      C * dtau 2 K ^ 2 * (1 + Real.log Y) := by
  obtain ⟨C1, hC1⟩ := smooth_one w
  obtain ⟨βL, CL, hCL⟩ := smooth_log w
  have hC10 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 1 le_rfl).2
  have hCL0 : 0 ≤ CL := by
    have h : 0 ≤ CL * (1 + Real.log 1) := (abs_nonneg _).trans (hCL 1 le_rfl).2
    simpa using h
  refine ⟨C1 + CL, by positivity, fun K hK hK1 Y hKY => ?_⟩
  have hK0 : K ≠ 0 := hK.ne_zero
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK0
  have hY1 : 1 ≤ Y := hK1'.trans hKY
  have hY0 : 0 < Y := by linarith
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hφ0 : (0 : ℝ) < Nat.totient K := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hK0)
  let f : ℕ → ℝ := fun M => Real.log M * BHB.MT.Hsym w.h (M / Y)
  have hfs : Summable f := (hCL Y hY1).1
  let F : ℕ → ℕ → ℝ := fun d M => if d ∣ M then f M else 0
  have hFs : ∀ d, Summable (F d) := fun d =>
    Summable.of_norm_bounded hfs.norm fun M => by
      simp only [F]; split_ifs <;> simp
  let A : ℝ := w.kap1 * Y * (Real.log Y + βL)
  let E : ℕ → ℝ := fun d => (∑' M : ℕ, F d M) - A / d
  have hE : ∀ d ∈ K.divisors, |E d| ≤ (C1 + CL) * (1 + Real.log Y) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdK : (d : ℝ) ≤ K := by exact_mod_cast Nat.divisor_le hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hZ1 : 1 ≤ Y / d := by rw [le_div_iff₀ hd0]; linarith
    obtain ⟨hs1, he1⟩ := hC1 (Y / d) hZ1
    obtain ⟨hsL, heL⟩ := hCL (Y / d) hZ1
    have hmult : ∑' M : ℕ, F d M = Real.log d * ∑' j : ℕ, BHB.MT.Hsym w.h (j / (Y / d)) +
        ∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / (Y / d)) := by
      rw [show (∑' M : ℕ, F d M) = ∑' M : ℕ, (if d ∣ M then f M else 0) from rfl,
        tsum_multiples hd1 f, ← tsum_mul_left, ← (hs1.mul_left _).tsum_add hsL]
      refine tsum_congr fun j => ?_
      have harg : ((j * d : ℕ) : ℝ) / Y = (j : ℝ) / (Y / d) := by
        push_cast; field_simp
      simp only [f]
      rw [harg]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [BHB.MT.Hsym_zero w]
      · have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
        rw [Nat.cast_mul, Real.log_mul hj0 hd0.ne']
        ring
    have hEd : E d = Real.log d * ((∑' j : ℕ, BHB.MT.Hsym w.h (j / (Y / d))) - w.kap1 * (Y / d)) +
        ((∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / (Y / d))) -
          w.kap1 * (Y / d) * (Real.log (Y / d) + βL)) := by
      simp only [E, A]
      rw [hmult, Real.log_div hY0.ne' hd0.ne']
      generalize (∑' j : ℕ, BHB.MT.Hsym w.h (j / (Y / d))) = S1
      generalize (∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / (Y / d))) = SL
      field_simp
      ring
    have hld : Real.log d ≤ Real.log Y := Real.log_le_log hd0 (hdK.trans hKY)
    have hld0 : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    have hlZ : Real.log (Y / d) ≤ Real.log Y :=
      Real.log_le_log (by linarith) (div_le_self hY0.le (by exact_mod_cast hd1))
    rw [hEd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hld0]
    have h1 := mul_le_mul_of_nonneg_left he1 hld0
    have h2 : CL * (1 + Real.log (Y / d)) ≤ CL * (1 + Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hCL0
    nlinarith

  have hexp : ∀ M : ℕ, Real.log M * rmean K M * BHB.MT.Hsym w.h (M / Y) =
      ∑ d ∈ K.divisors, ((d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K) * F d M := by
    intro M
    rw [rmean_ramanujan hK M, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [F, f]
    split_ifs <;> ring
  have hR : ∑' M : ℕ, Real.log M * rmean K M * BHB.MT.Hsym w.h (M / Y) =
      ∑ d ∈ K.divisors, ((d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K) *
        (A / d + E d) := by
    rw [tsum_congr hexp, Summable.tsum_finsetSum (fun d _ => (hFs d).mul_left _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [tsum_mul_left]
    simp only [E]
    ring
  have hmu : ∑ d ∈ K.divisors, (ArithmeticFunction.moebius (K / d) : ℝ) = 0 := by
    rw [Nat.sum_div_divisors K (fun x => (ArithmeticFunction.moebius x : ℝ)),
      BHB.MT.SM1.sum_divisors_moebius, if_neg hK1]
  have hA : ∑ d ∈ K.divisors, ((d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K) *
      (A / d) = A / Nat.totient K * ∑ d ∈ K.divisors, (ArithmeticFunction.moebius (K / d) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    field_simp
  have hR2 : ∑' M : ℕ, Real.log M * rmean K M * BHB.MT.Hsym w.h (M / Y) =
      ∑ d ∈ K.divisors, ((d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K) * E d := by
    rw [hR]
    simp only [mul_add, Finset.sum_add_distrib, hA, hmu, mul_zero, zero_add]
  rw [hR2]
  have hKφ : (K : ℝ) / Nat.totient K ≤ dtau 2 K := div_totient_le (Nat.one_le_iff_ne_zero.mpr hK0)
  have hτ0 : 0 ≤ dtau 2 K := dtau_nonneg 2 K
  have hc : ∀ d ∈ K.divisors,
      |(d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K * E d| ≤
        (K : ℝ) / Nat.totient K * ((C1 + CL) * (1 + Real.log Y)) := by
    intro d hd
    have hdK : (d : ℝ) ≤ K := by exact_mod_cast Nat.divisor_le hd
    have hμ : |(ArithmeticFunction.moebius (K / d) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hφ0, Nat.abs_cast]
    have h1 : (d : ℝ) * |(ArithmeticFunction.moebius (K / d) : ℝ)| ≤ K := by
      nlinarith [Nat.cast_nonneg (α := ℝ) d, abs_nonneg ((ArithmeticFunction.moebius (K / d) : ℝ))]
    exact mul_le_mul (div_le_div_of_nonneg_right h1 hφ0.le) (hE d hd) (abs_nonneg _) (by positivity)
  calc |∑ d ∈ K.divisors, (d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K * E d|
      ≤ ∑ d ∈ K.divisors, |(d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K * E d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ K.divisors, (K : ℝ) / Nat.totient K * ((C1 + CL) * (1 + Real.log Y)) :=
        Finset.sum_le_sum hc
    _ = dtau 2 K * ((K : ℝ) / Nat.totient K) * ((C1 + CL) * (1 + Real.log Y)) := by
        rw [Finset.sum_const, nsmul_eq_mul, dtau_two]; ring
    _ ≤ dtau 2 K * dtau 2 K * ((C1 + CL) * (1 + Real.log Y)) := by gcongr
    _ = (C1 + CL) * dtau 2 K ^ 2 * (1 + Real.log Y) := by ring

theorem J_unit (w : Weight) (T : ℝ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ∣ n) : Jk w T k n = 0 := by
  unfold Jk
  rw [sub_eq_zero]
  refine tsum_congr fun M => ?_
  obtain ⟨j, rfl⟩ := hkn
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hx : ((M * (k * j) : ℕ) : ℝ) / k = ((M * j : ℕ) : ℝ) := by
    push_cast; field_simp
  have hdvd : k ∣ M * (k * j) := Dvd.dvd.mul_left (Dvd.intro j rfl) M
  have hr : rmean k (M * (k * j)) = 1 := by
    unfold rmean
    rw [Nat.gcd_eq_left hdvd, Nat.div_self (by omega)]
    simp
  have h1 : BHB.e ((M * j : ℕ) : ℝ) = 1 := BHB.e_natCast _
  have h2 : BHB.e (-((M * j : ℕ) : ℝ)) = 1 := by
    have h := BHB.e_intCast (-((M * j : ℕ) : ℤ))
    rwa [Int.cast_neg, Int.cast_natCast] at h
  rw [hx, hr]
  unfold wtwo wmean
  rw [h1, h2]
  push_cast
  ring

theorem tsum_wtwo_eq_twist (w : Weight) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hY : 1 ≤ k * T / (2 * π * n)) :
    ∑' M : ℕ, (lgf M : ℂ) * wtwo w.h T (((M * n : ℕ) : ℝ) / k) =
      ReflectedLog.twist (hside w.h (-1)) (k * T / (2 * π * n)) (-((n : ℝ) / k)) +
      ReflectedLog.twist (hside w.h 1) (k * T / (2 * π * n)) ((n : ℝ) / k) := by
  have hm := adm_hside w (s := -1) (Or.inr rfl)
  have hp := adm_hside w (s := 1) (Or.inl rfl)
  unfold ReflectedLog.twist
  rw [← (ReflectedLog.twist_summable hm hY _).tsum_add (ReflectedLog.twist_summable hp hY _)]
  refine tsum_congr fun M => ?_
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hx : ((M * n : ℕ) : ℝ) / k = (M : ℝ) * ((n : ℝ) / k) := by push_cast; ring
  have harg : 2 * π * ((M : ℝ) * ((n : ℝ) / k)) / T = (M : ℝ) / (k * T / (2 * π * n)) := by
    field_simp
  simp only [wtwo, hside, hx, harg, Complex.real_smul, lgf, Int.cast_neg, Int.cast_one, neg_one_mul,
    one_mul, mul_neg]
  push_cast
  ring

theorem tsum_wmean_eq (w : Weight) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : Squarefree k) (hn : 1 ≤ n) :
    ∑' M : ℕ, (lgf M : ℂ) * wmean w.h T (((M * n : ℕ) : ℝ) / k) (rmean k (M * n)) =
      ((∑' M : ℕ, Real.log M * rmean (k / Nat.gcd n k) M *
        BHB.MT.Hsym w.h (M / (k * T / (2 * π * n))) : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun M => ?_
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne_zero
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have harg : 2 * π * (((M * n : ℕ) : ℝ) / k) / T = (M : ℝ) / (k * T / (2 * π * n)) := by
    push_cast; field_simp
  rw [BHB.MT.rmean_mul_right hk, wmean, harg, BHB.MT.Hsym, lgf]
  push_cast
  ring

theorem J_bound (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
    Squarefree k → ¬ k ∣ n → (k : ℝ) ≤ k * T / (2 * π * n) →
    ‖Jk w T k n‖ ≤ C * (1 + Real.log (k * T / (2 * π * n))) *
      (1 / |Real.sin (π * ((n : ℝ) / k))| + dtau 2 k ^ 2) := by
  obtain ⟨Cm, hCm0, hCm⟩ := ReflectedLog.twisted_log (adm_hside w (s := -1) (Or.inr rfl))
  obtain ⟨Cp, hCp0, hCp⟩ := ReflectedLog.twisted_log (adm_hside w (s := 1) (Or.inl rfl))
  obtain ⟨CR, hCR0, hCR⟩ := R_bound w
  refine ⟨Cm + Cp + CR, by positivity, fun T hT k n hk hn hsq hkn hkY => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hY1 : 1 ≤ k * T / (2 * π * n) := hk1.trans hkY
  have hlY : 0 ≤ Real.log (k * T / (2 * π * n)) := Real.log_nonneg hY1
  have hsin : Real.sin (π * ((n : ℝ) / k)) ≠ 0 := by
    have h := BHB.M2.sin_ne_zero_of_not_dvd hk (Nat.coprime_one_left k) hkn
    simpa only [Nat.cast_one, mul_one] using h
  have hsin' : Real.sin (π * (-((n : ℝ) / k))) ≠ 0 := by
    rw [mul_neg, Real.sin_neg]; exact neg_ne_zero.mpr hsin
  have habs : |Real.sin (π * (-((n : ℝ) / k)))| = |Real.sin (π * ((n : ℝ) / k))| := by
    rw [mul_neg, Real.sin_neg, abs_neg]
  have hspos : 0 < |Real.sin (π * ((n : ℝ) / k))| := abs_pos.mpr hsin
  have hKdvd : k / Nat.gcd n k ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n k)
  have hKsq : Squarefree (k / Nat.gcd n k) := hsq.squarefree_of_dvd hKdvd
  have hK1 : k / Nat.gcd n k ≠ 1 := by
    intro h
    apply hkn
    have hg : Nat.gcd n k ∣ k := Nat.gcd_dvd_right n k
    have he : k = Nat.gcd n k := by
      have := Nat.div_mul_cancel hg
      rw [h, one_mul] at this
      exact this.symm
    rw [he]
    exact Nat.gcd_dvd_left n k
  have hKk : ((k / Nat.gcd n k : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.div_le_self k _
  have hτ : dtau 2 (k / Nat.gcd n k) ≤ dtau 2 k := dtau_dvd_le (by norm_num) hKdvd (by omega)
  have hτ0 : 0 ≤ dtau 2 (k / Nat.gcd n k) := dtau_nonneg 2 _
  have hτ2 : dtau 2 (k / Nat.gcd n k) ^ 2 ≤ dtau 2 k ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
  have hJ : Jk w T k n = ReflectedLog.twist (hside w.h (-1)) (k * T / (2 * π * n)) (-((n : ℝ) / k)) +
      ReflectedLog.twist (hside w.h 1) (k * T / (2 * π * n)) ((n : ℝ) / k) -
      ((∑' M : ℕ, Real.log M * rmean (k / Nat.gcd n k) M *
        BHB.MT.Hsym w.h (M / (k * T / (2 * π * n))) : ℝ) : ℂ) := by
    unfold Jk
    rw [tsum_wtwo_eq_twist w hT hk hn hY1, tsum_wmean_eq w hT hsq hn]
  rw [hJ]
  have h1 := hCm _ hY1 _ hsin'
  rw [habs] at h1
  have h2 := hCp _ hY1 _ hsin
  have h3 := hCR _ hKsq hK1 _ (hKk.trans hkY)
  refine (norm_sub_le (E := ℂ) _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add (norm_add_le (E := ℂ) _ _) le_rfl).trans ?_
  set a := 1 + Real.log (k * T / (2 * π * n))
  set s := |Real.sin (π * ((n : ℝ) / k))|
  have ha : 0 ≤ a := by positivity
  have hu : 0 ≤ 1 / s := by positivity
  have hτk : 0 ≤ dtau 2 k ^ 2 := by positivity
  have e1 : Cm * a / s = Cm * a * (1 / s) := by ring
  have e2 : Cp * a / s = Cp * a * (1 / s) := by ring
  rw [e1] at h1
  rw [e2] at h2
  nlinarith [mul_nonneg (mul_nonneg hCR0 ha) (sub_nonneg.mpr hτ2), mul_nonneg (mul_nonneg hCm0 ha) hτk,
    mul_nonneg (mul_nonneg hCp0 ha) hτk, mul_nonneg (mul_nonneg hCR0 ha) hu]

theorem abs_bcoef_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) :
    |bcoefP taper78 θ T k| ≤ 1 := by
  have hP : ∀ x ∈ Set.Icc (0 : ℝ) 1, |dataU.P x| ≤ 1 := by
    intro x hx
    show |taper78 x| ≤ 1
    have e : taper78 x = 89 / 50 * x - 39 / 50 * x ^ 2 := by unfold taper78; norm_num
    rw [e, abs_le]
    obtain ⟨h0, h1⟩ := hx
    constructor <;> nlinarith
  exact LowBand.abs_b_le dataU hP hT hk

theorem log_part (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
    ‖∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
      ∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n‖ ≤ C * T := by
  obtain ⟨CJ, hCJ0, hCJ⟩ := J_bound w
  have hθ0 : (0 : ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hε : (0 : ℝ) < 1 - 2 * θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  obtain ⟨T₁, _, hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε 7
  refine ⟨480 * CJ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T₁,
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2 * π)] with T he hT₁ hTε
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 < T := (Real.log_pos_iff hT0.le).mp (by linarith)
  have h2θ : T ^ θ * T ^ θ = T ^ (2 * θ) := LargeCondAux.rpow_theta_sq hT0
  have hTsplit : T ^ (1 - 2 * θ) * T ^ (2 * θ) = T := by
    rw [← Real.rpow_add hT0]; norm_num
  have hTM : 2 * π * T ^ (2 * θ) ≤ T :=
    (mul_le_mul_of_nonneg_right hTε (by positivity)).trans_eq hTsplit
  have h2θT : T ^ (2 * θ) ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)).trans_eq (Real.rpow_one T)
  have hθT : T ^ θ ≤ T ^ (2 * θ) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
  have hS : ∀ n ∈ pairGt T, 1 ≤ n ∧ n ≤ ⌊T ^ (2 * θ)⌋₊ ∧ (n : ℝ) ≤ T ^ (2 * θ) := by
    intro n hn
    obtain ⟨h1, h2⟩ := LargeCondAux.pairSet_bounds (Finset.mem_filter.mp hn).1
    rw [h2θ] at h2
    exact ⟨h1, Nat.le_floor h2, h2⟩
  have hKr : ∀ k ∈ Krange θ T, 1 ≤ k ∧ (k : ℝ) ≤ T ^ θ ∧ k ≤ ⌊T ^ (2 * θ)⌋₊ := by
    intro k hk
    obtain ⟨h1, h2⟩ := Asm.mem_Krange hk
    exact ⟨h1, h2, Nat.le_floor (h2.trans hθT)⟩
  set M := ⌊T ^ (2 * θ)⌋₊ with hMdef
  set L := Real.log T with hLdef
  have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hcard : ((pairGt T).card : ℝ) ≤ M := by
    have hsub : pairGt T ⊆ Finset.Icc 1 M := fun n hn =>
      Finset.mem_Icc.mpr ⟨(hS n hn).1, (hS n hn).2.1⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    exact_mod_cast (by omega : (pairGt T).card ≤ M)

  have hterm : ∀ k ∈ Krange θ T, ‖((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
      ∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n‖ ≤ dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by
    intro k hk
    obtain ⟨hk1, hkT, hkM⟩ := hKr k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hτ1 : 1 ≤ dtau 2 k ^ 2 := one_le_pow₀ (one_le_dtau (by norm_num) (by omega))
    have hRHS : 0 ≤ dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hsq : Squarefree k
    · have hb : |bcoefP taper78 θ T k / k| ≤ 1 / k := by
        rw [abs_div, abs_of_pos hk0]
        exact div_le_div_of_nonneg_right (abs_bcoef_le hT1 hk) hk0.le
      have hkT' : (k : ℝ) ≤ T := hkT.trans (hθT.trans h2θT)
      have hlk : Real.log k ≤ L := Real.log_le_log hk0 hkT'
      have hlk0 := Real.log_natCast_nonneg k
      have hn_bound : ∀ n ∈ pairGt T, ‖(zk T k n : ℂ) * Jk w T k n‖ ≤
          (if ¬ k ∣ n then 6 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + dtau 2 k ^ 2)
            else 0) := by
        intro n hn
        obtain ⟨hn1, _, hnT⟩ := hS n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        by_cases hkn : k ∣ n
        · rw [if_neg (not_not.mpr hkn), J_unit w T hk1 hkn, mul_zero, norm_zero]
        rw [if_pos hkn]
        have hpi : 0 < 2 * π * n := by positivity
        have hnT' : 2 * π * n ≤ T :=
          (mul_le_mul_of_nonneg_left hnT (by positivity)).trans hTM
        have hY : (k : ℝ) ≤ k * T / (2 * π * n) := by
          rw [le_div_iff₀ hpi]; exact mul_le_mul_of_nonneg_left hnT' hk0.le
        have h1 : (1 : ℝ) ≤ 2 * π * n := by
          have hp3 := Real.pi_gt_three
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          calc (1 : ℝ) ≤ 2 * π * 1 := by linarith
            _ ≤ 2 * π * n := mul_le_mul_of_nonneg_left hn1' (by positivity)
        have hYle : k * T / (2 * π * n) ≤ T * T := by
          rw [div_le_iff₀ hpi]
          calc (k : ℝ) * T ≤ T * T := mul_le_mul_of_nonneg_right hkT' hT0.le
            _ ≤ T * T * (2 * π * n) := le_mul_of_one_le_right (by positivity) h1
        have hYpos : 0 < k * T / (2 * π * n) := by positivity
        have hlogY : 1 + Real.log (k * T / (2 * π * n)) ≤ 3 * L := by
          have h := Real.log_le_log hYpos hYle
          rw [Real.log_mul hT0.ne' hT0.ne'] at h
          linarith
        have hJb := hCJ T hT0 k n hk1 hn1 hsq hkn hY
        have hz : |zk T k n| ≤ 2 * L := by
          have hln : Real.log n ≤ L := Real.log_le_log hn0 (hnT.trans h2θT)
          have hln0 := Real.log_natCast_nonneg n
          unfold zk
          rw [abs_mul]
          have hd : |Real.log n - Real.log k| ≤ L := by
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul (LargeCondAux.abs_ylong_le hT1 n) hd (abs_nonneg _) (by norm_num)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hX : 0 ≤ 1 / |Real.sin (π * ((n : ℝ) / k))| + dtau 2 k ^ 2 := by positivity
        calc |zk T k n| * ‖Jk w T k n‖
            ≤ (2 * L) * (CJ * (3 * L) * (1 / |Real.sin (π * ((n : ℝ) / k))| + dtau 2 k ^ 2)) :=
              mul_le_mul hz (hJb.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogY hCJ0) hX)) (norm_nonneg _) (by positivity)
          _ = 6 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + dtau 2 k ^ 2) := by ring
      have hsp := ReflectedLog.label_spacing hk1 ((pairGt T).filter (fun n => ¬ k ∣ n))
        (M := M) (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩)
      have hcf : (((pairGt T).filter (fun n => ¬ k ∣ n)).card : ℝ) ≤ M :=
        (by exact_mod_cast Finset.card_filter_le _ _ : (((pairGt T).filter (fun n => ¬ k ∣ n)).card : ℝ)
          ≤ (pairGt T).card).trans hcard
      have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
      have hsum : ‖∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n‖ ≤ 30 * CJ * L ^ 3 * M * dtau 2 k ^ 2 := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hn_bound).trans ?_)
        rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul]
        have h1 : (M + (k : ℝ)) * (1 + Real.log k) ≤ 4 * L * M := by
          calc (M + (k : ℝ)) * (1 + Real.log k) ≤ (2 * M) * (2 * L) :=
                mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
            _ = 4 * L * M := by ring
        have h2 : (((pairGt T).filter (fun n => ¬ k ∣ n)).card : ℝ) * dtau 2 k ^ 2 ≤
            M * dtau 2 k ^ 2 := mul_le_mul_of_nonneg_right hcf (by positivity)
        have h3 : 6 * CJ * L ^ 2 * (4 * L * M + M * dtau 2 k ^ 2) ≤
            30 * CJ * L ^ 3 * M * dtau 2 k ^ 2 := by
          have hA : 4 * L * M ≤ 4 * L * M * dtau 2 k ^ 2 :=
            le_mul_of_one_le_right (by positivity) hτ1
          have hB : M * dtau 2 k ^ 2 ≤ L * (M * dtau 2 k ^ 2) :=
            le_mul_of_one_le_left (by positivity) hL
          have hC : 0 ≤ 6 * CJ * L ^ 2 := by positivity
          calc 6 * CJ * L ^ 2 * (4 * L * M + M * dtau 2 k ^ 2)
              ≤ 6 * CJ * L ^ 2 * (4 * L * M * dtau 2 k ^ 2 + L * (M * dtau 2 k ^ 2)) :=
                mul_le_mul_of_nonneg_left (add_le_add hA hB) hC
            _ = 30 * CJ * L ^ 3 * M * dtau 2 k ^ 2 := by ring
        refine le_trans ?_ h3
        exact mul_le_mul_of_nonneg_left (add_le_add (hsp.trans h1) h2) (by positivity)
      calc |bcoefP taper78 θ T k / k| * ‖∑ n ∈ pairGt T, (zk T k n : ℂ) * Jk w T k n‖
          ≤ 1 / k * (30 * CJ * L ^ 3 * M * dtau 2 k ^ 2) :=
            mul_le_mul hb hsum (norm_nonneg _) (by positivity)
        _ = dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by ring
    · have hb0 : bcoefP taper78 θ T k = 0 := LowBand.b_eq_zero_of_not_squarefree dataU hsq
      rw [hb0, zero_div, abs_zero, zero_mul]
      exact hRHS

  have hKsum : ∑ k ∈ Krange θ T, dtau 2 k ^ 2 / k ≤ 16 * L ^ 4 := by
    have hN := sum_dtau_pow_div_le 2 2 ⌊T ^ θ⌋₊
    have hNle : ((⌊T ^ θ⌋₊ : ℕ) : ℝ) ≤ T :=
      (Nat.floor_le (by positivity)).trans (hθT.trans h2θT)
    have hlN : Real.log (⌊T ^ θ⌋₊ : ℕ) ≤ L := by
      rcases Nat.eq_zero_or_pos ⌊T ^ θ⌋₊ with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast h) hNle
    have hlN0 := Real.log_natCast_nonneg ⌊T ^ θ⌋₊
    have h4 : (1 + Real.log (⌊T ^ θ⌋₊ : ℕ)) ^ (2 ^ 2) ≤ (2 * L) ^ 4 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hK : Krange θ T = Finset.Icc 1 ⌊T ^ θ⌋₊ := rfl
    rw [hK]
    calc _ ≤ _ := hN
      _ ≤ (2 * L) ^ 4 := h4
      _ = 16 * L ^ 4 := by ring
  have hfin : L ^ 7 * M ≤ T := by
    have hM : (M : ℝ) ≤ T ^ (2 * θ) := Nat.floor_le (by positivity)
    have hp := hpow T hT₁
    have hsplit : T ^ (2 * θ) = T * T ^ (-(1 - 2 * θ)) := by
      rw [← Real.rpow_one_add' hT0.le (by norm_num [θ, ShortProbe.RealResidual.lengthExponent])]
      norm_num
    calc L ^ 7 * M ≤ L ^ 7 * T ^ (2 * θ) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = T * (T ^ (-(1 - 2 * θ)) * L ^ 7) := by rw [hsplit]; ring
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left hp hT0.le
      _ = T := mul_one T
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  calc (∑ k ∈ Krange θ T, dtau 2 k ^ 2 / k) * (30 * CJ * L ^ 3 * M)
      ≤ 16 * L ^ 4 * (30 * CJ * L ^ 3 * M) := mul_le_mul_of_nonneg_right hKsum (by positivity)
    _ = 480 * CJ * (L ^ 7 * M) := by ring
    _ ≤ 480 * CJ * T := mul_le_mul_of_nonneg_left hfin (by positivity)

end LongDevAux

theorem dev_long (hRH : RiemannHypothesis) (w : BHB.Weight) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖longData.LinV w T - longData.MainV w T‖ ≤ C * T * Real.log T := by
  have _ := hRH
  obtain ⟨C₁, hC₁, h₁⟩ := LongDevAux.dev_bound_long w (s := 1) (Or.inl rfl)
  obtain ⟨C₂, hC₂, h₂⟩ := LongDevAux.dev_bound_long w (s := -1) (Or.inr rfl)
  obtain ⟨C₃, hC₃, h₃⟩ := LongDevAux.log_part w
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop (Real.exp 1)] with T h1 h2 h3 he
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 < T := (Real.log_pos_iff hT0.le).mp (by linarith)
  rw [LongDevAux.LinV_sub_MainV_eq w hT1]
  have hA : ‖∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
      (BHB.Arith.Dev w.h T (LongDevAux.a1 T) k 1 + BHB.Arith.Dev w.h T (LongDevAux.a1 T) k (-1))‖ ≤
      BHB.Arith.DevSum w.h θ T (LongDevAux.a1 T) 1 +
        BHB.Arith.DevSum w.h θ T (LongDevAux.a1 T) (-1) := by
    unfold BHB.Arith.DevSum
    rw [← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (BHB.Arith.Asm.mem_Krange hk).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_add]
    have hb : |bcoefP taper78 θ T k / k| ≤ 1 / k := by
      rw [abs_div, abs_of_pos hk0]
      exact div_le_div_of_nonneg_right (LongDevAux.abs_bcoef_le hT1 hk) hk0.le
    exact mul_le_mul hb (norm_add_le _ _) (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  have hCT : (C₁ + C₂ + C₃) * T ≤ (C₁ + C₂ + C₃) * T * Real.log T :=
    le_mul_of_one_le_right (by positivity) hL
  linarith [hA]

end D9
end
end Src_D9_Long_Dev
