/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer044
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_Distinct67_WPD_LongDev_SmallCond

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith

namespace LongDev

set_option maxHeartbeats 4000000 in

theorem scu_gen {θ' θ₁ h : ℝ} (hθ0 : 0 < θ') (hθ'₁ : θ' < θ₁) (hθ₁ : θ₁ < 1 / 2) (hh : h < 1)
    {H : ℝ → ℝ} (hH : Adm H) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      SCU θ' H T A (dconv (fun n => if T ^ θ₁ < (n : ℝ) then a T n else 0) BHB.MT.kap2)
        (C / Real.log T ^ B) := by
  classical
  set R' := max R 1 with hR'
  have hR'1 : 1 ≤ R' := le_max_right _ _
  have hRR : R ≤ R' := le_max_left _ _
  have hR'0 : (0 : ℝ) < R' := by exact_mod_cast hR'1
  set c := (θ₁ - θ') / (2 * R') with hcdef
  have hc : 0 < c := div_pos (by linarith) (by positivity)
  obtain ⟨K, hK, hwin⟩ := SCU.window_gen A (B + 1) hH hc
  obtain ⟨C₀, hC₀⟩ := hH.decay 6
  obtain ⟨Kd, hKd, hkd⟩ := DB.tsum_decay_le 2
  set Mb := |M| + 1 with hMb
  have hMb0 : 0 < Mb := by positivity
  set Cb := Mb * |C₀| * Kd * (3240 * π) + 3 with hCb
  obtain ⟨T₁, hT₁3, hpow⟩ := eventually_rpow_neg_mul_log_pow_le (half_pos hc) (B + 11)
  refine ⟨2 * (2 * K * Mb + 1), by positivity, ?_⟩
  have h1h : 0 < 1 - h := by linarith
  filter_upwards [hwin, ha, eventually_ge_atTop T₁, eventually_ge_atTop (Real.exp Cb),
    (tendsto_rpow_atTop h1h).eventually_ge_atTop (2 * π), (tendsto_rpow_atTop hc).eventually_ge_atTop 2]
    with T hW hcT hTT₁ hTe hTh hTc
  intro g r q ψ hg hr hq hqA hcap hψ

  have hT3 : 3 ≤ T := hT₁3.trans hTT₁
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  set L := Real.log T with hLdef
  have hLC : Cb ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hT0]; exact hTe
  have hL3 : 3 ≤ L := by
    have : 0 ≤ Mb * |C₀| * Kd * (3240 * π) := by positivity
    linarith
  have hL0 : 0 < L := by linarith
  have hχ : ψ ≠ 1 := BHB.Arith.SC9.primitive_ne_one hq hψ
  rw [Real.rpow_natCast] at hqA
  have hθ'1 : θ' ≤ 1 := by linarith
  have hθT : T ^ θ' ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1.le hθ'1).trans_eq (Real.rpow_one T)
  have hgrq₁ : g ≤ g * r * q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hgθ : (g:ℝ) ≤ T ^ θ' := (show (g:ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast hgrq₁).trans hcap
  have hgT : (g:ℝ) ≤ T := hgθ.trans hθT
  have hrgT : ((r*g:ℕ):ℝ) ≤ T := by
    have h' : r * g ≤ g * r * q := by
      rw [mul_comm r g]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (show ((r*g:ℕ):ℝ) ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h').trans (hcap.trans hθT)
  have hqr : (q:ℝ)*r ≤ T := by
    have h' : q * r ≤ g * r * q := by
      simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.le_mul_of_pos_left (q*r) hg
    exact (show (q:ℝ)*r ≤ ((g*r*q:ℕ):ℝ) by exact_mod_cast h').trans (hcap.trans hθT)
  have hqr2 : (2:ℝ) ≤ (q:ℝ)*r := by
    have : 2 ≤ q * r := (show 2 ≤ q from hq).trans (Nat.le_mul_of_pos_right q hr)
    exact_mod_cast this
  set S := (q:ℝ)*r*T/(2*π) with hSdef
  have hπ : 0 < 2 * π := by positivity
  have hS : 0 < S := by positivity
  have hS₁ : S ≤ (q:ℝ)*r*T := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  have hS₂ : S ≤ T^2 := hS₁.trans (by nlinarith [mul_le_mul_of_nonneg_right hqr hT0.le])
  have hTS : T / π ≤ S := by
    rw [hSdef, div_le_div_iff₀ (by positivity) hπ]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hqr2) hT0.le) Real.pi_pos.le]
  have hTh' : T ^ h * (2 * π) ≤ T := by
    have he : T ^ h * T ^ (1 - h) = T := by rw [← Real.rpow_add hT0]; norm_num
    calc T ^ h * (2 * π) ≤ T ^ h * T ^ (1 - h) := mul_le_mul_of_nonneg_left hTh (by positivity)
      _ = T := he
  have hThS : T ^ h ≤ S := by
    have : T ^ h ≤ T / (2 * π) := by rw [le_div_iff₀ hπ]; exact hTh'
    exact this.trans ((div_le_div_of_nonneg_left hT0.le (by positivity)
      (by linarith [Real.pi_pos])).trans hTS)
  have hThT : T ^ h ≤ T := by
    have h2 : T ^ h ≤ T / (2 * π) := by rw [le_div_iff₀ hπ]; exact hTh'
    exact h2.trans (div_le_self hT0.le (by linarith [Real.pi_gt_three]))
  set N := ⌊T⌋₊ with hNdef
  have hN : T ^ h ≤ (N : ℝ) := by
    have h2 : T ^ h ≤ T / (2 * π) := by rw [le_div_iff₀ hπ]; exact hTh'
    have h3 : T / (2 * π) ≤ T - 1 := by
      rw [div_le_iff₀ hπ]; nlinarith [Real.pi_gt_three]
    exact h2.trans (h3.trans (Nat.sub_one_lt_floor T).le)
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT0.le

  set Z := ⌈T ^ c⌉₊ with hZdef
  have hZc : T ^ c ≤ (Z : ℝ) := Nat.le_ceil _
  have hZ1 : 1 ≤ Z := by
    have : (1 : ℝ) ≤ Z := by linarith
    exact_mod_cast this
  have hZ2 : (Z : ℝ) ≤ T ^ ((θ₁ - θ') / R') := by
    have hc2 : (θ₁ - θ') / R' = c + c := by rw [hcdef]; field_simp; ring
    rw [hc2, Real.rpow_add hT0]
    have h1 : (Z : ℝ) ≤ T ^ c + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hT0.le c)).le
    have h2 : T ^ c + 1 ≤ T ^ c * T ^ c := by nlinarith [hTc]
    linarith
  have hsqZ : T ^ (c / 2) ≤ Real.sqrt Z := by
    rw [show T ^ (c / 2) = Real.sqrt (T ^ c) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf]
    exact Real.sqrt_le_sqrt hZc
  have hTc2 : 1 ≤ T ^ (c / 2) := Real.one_le_rpow hT1.le (by linarith)

  set v : ℕ → ℝ := fun n => if T ^ θ₁ < (n : ℝ) then a T n else 0 with hvdef
  have hM0 : 0 ≤ M := by
    have h1 := hcT.bdd 1
    rw [Nat.primeFactors_one, Finset.prod_empty, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hab : ∀ n, |a T n| ≤ |M| := by
    intro n
    by_cases han : a T n = 0
    · rw [han, abs_zero]; exact abs_nonneg _
    obtain ⟨hn1, hnT, -⟩ := hcT.supp n han
    have hp : ∀ p ∈ n.primeFactors, 0 ≤ un T p ∧ un T p ≤ 1 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      refine ⟨div_nonneg (Real.log_natCast_nonneg p) hL0.le, ?_⟩
      rw [un, div_le_one hL0]
      exact Real.log_le_log (by exact_mod_cast hpp.pos) ((Nat.cast_le.mpr hpn).trans (hnT.trans hThT))
    have h0 : 0 ≤ ∏ p ∈ n.primeFactors, un T p := Finset.prod_nonneg fun p h => (hp p h).1
    have h1 : ∏ p ∈ n.primeFactors, un T p ≤ 1 :=
      Finset.prod_le_one₀ (fun p h => (hp p h).1) fun p h => (hp p h).2
    calc |a T n| ≤ M * ∏ p ∈ n.primeFactors, un T p := hcT.bdd n
      _ ≤ |M| * 1 := mul_le_mul (le_abs_self M) h1 h0 (abs_nonneg _)
      _ = |M| := mul_one _
  have hv0 : v 0 = 0 := by
    simp only [hvdef]; rw [if_neg (by push_cast; exact not_lt.mpr (Real.rpow_nonneg hT0.le _))]
  have hvb : ∀ n, |v n| ≤ Mb := by
    intro n; simp only [hvdef]; split_ifs
    · exact (hab n).trans (by linarith)
    · simp; linarith

  let Wt : ℕ → ℝ → ℝ := fun m => if hm : 1 ≤ m then Classical.choose (hcT.bv m hm) else fun _ => 0
  have hWt : ∀ m, 1 ≤ m → (∀ t, 0 ≤ t → |Wt m t| ≤ M) ∧
      eVariationOn (Wt m) (Set.Ici 0) ≤ ENNReal.ofReal M ∧
      ∀ p, p.Prime → ¬ p ∣ m → a T (p * m) = un T p * Wt m (un T p) := by
    intro m hm
    have hs := Classical.choose_spec (hcT.bv m hm)
    simp only [Wt, dif_pos hm]
    exact hs
  have hc1 : 2 * π / ((q:ℝ) * r * T) = 1 / S := by rw [hSdef]; field_simp
  rw [hc1, rd_dconv v BHB.MT.kap2 hg r]
  have hDB : ∀ d ∈ g.divisors, ∃ (s : ℕ) (Bd : ℝ),
      DB s Bd (dconv (rd v d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r)) := by
    intro d hd
    have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
    exact BHB.Arith.SC9.exists_DB_dconv ⟨2, Mb, D9.LargeCondAux.DB_rd_of_bdd hMb0.le hv0 hvb d _⟩
      ⟨2, _, HighPrime.reduced_kap2_DB hgd r⟩
  rw [TW0_sum hH g.divisors _ hDB (by positivity) ψ]
  set E := (2 * K * Mb + 1) * S / L ^ (B + 2) with hE
  have hper : ∀ d ∈ g.divisors,
      ‖TW0 H (dconv (rd v d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r)) (1/S) ψ‖ ≤ E := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hgd : 1 ≤ g / d := Nat.div_pos (Nat.divisor_le hd) hd1
    have hdT : (d:ℝ) ≤ T ^ θ' := (show (d:ℝ) ≤ g by exact_mod_cast Nat.le_of_dvd hg hdg).trans hgθ
    have hdT' : (d:ℝ) ≤ T := hdT.trans hθT
    set Dm := r * (g / d) with hDm
    have hDm1 : 1 ≤ Dm := Nat.mul_pos hr hgd
    have hDmT : (Dm:ℝ) ≤ T := by
      have : Dm ≤ r * g := Nat.mul_le_mul_left r (Nat.div_le_self g d)
      exact (show (Dm:ℝ) ≤ ((r*g:ℕ):ℝ) by exact_mod_cast this).trans hrgT
    have hgdT : ((g / d : ℕ) : ℝ) ≤ T :=
      (show ((g/d:ℕ):ℝ) ≤ g by exact_mod_cast Nat.div_le_self g d).trans hgT
    have hu := D9.LargeCondAux.DB_rd_of_bdd hMb0.le hv0 hvb d Dm
    have hκ := HighPrime.reduced_kap2_DB hgd r
    set F := Finset.Icc 1 N with hFdef
    have hF : ∀ m ∉ F, rd v d Dm m = 0 := by
      intro m hm
      unfold rd
      split_ifs with hcop
      · simp only [hvdef]
        split_ifs with hlow
        · by_contra hne
          obtain ⟨hn1, hnT, -⟩ := hcT.supp _ hne
          apply hm
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · rcases Nat.eq_zero_or_pos m with h0 | h0
            · rw [h0, mul_zero] at hn1; omega
            · exact h0
          · have : ((m:ℕ):ℝ) ≤ ((d*m:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m hd1
            exact Nat.le_floor (this.trans (hnT.trans hThT))
        · rfl
      · rfl
    rw [D9.L3.TW0_dconv_fin hH hu hκ (by positivity : (0:ℝ) < 1/S) ψ F hF]
    have hψmul : ∀ x y : ℕ, ψ ((x * y : ℕ) : ZMod q) = ψ (x : ZMod q) * ψ (y : ZMod q) := by
      intro x y; rw [Nat.cast_mul, map_mul]
    set Bset := F.filter (fun m => SCU.Qset d Z m = ∅) with hBset

    have hsplit : ∀ j : ℕ, (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) *
        ∑ m ∈ F, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
        ∑ m₀ ∈ F, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
          SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
            (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j +
        (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) *
          ∑ m ∈ Bset, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) := by
      intro j
      have hs := SCU.split_sum (θ₁ := θ₁) hcT hT1 d Dm Z N hd1 hN Wt (fun m hm => (hWt m hm).2.2)
        (fun m => ψ (m : ZMod q)) hψmul (fun m => (H (1 / S * j * m) : ℂ))
      beta_reduce at hs
      have hs' : ∑ m ∈ F, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
          ∑ m₀ ∈ F, (if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) *
            ∑ p ∈ SCU.prange T θ₁ h d Dm Z m₀, ((un T p * Wt (d * m₀) (un T p) : ℝ) : ℂ) *
              ψ (p : ZMod q) * (H (1 / S * j * ((m₀ * p : ℕ) : ℝ)) : ℂ) +
          ∑ m ∈ Bset, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ) := hs
      rw [hs', mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m₀ hm₀ => ?_
      rw [SCU.prange_sum_eq hT1 hS ψ H (Wt (d * m₀)) d Dm Z m₀ j (Finset.mem_Icc.mp hm₀).1]
      unfold SCU.blk
      ring

    have hwm₀ : ∀ m₀ ∈ F, Summable (SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀)) ∧
        ‖∑' j, SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ K * M * (S / m₀) / L ^ (B + 1 + 1) := by
      intro m₀ hm₀
      obtain ⟨hm₀1, hm₀N⟩ := Finset.mem_Icc.mp hm₀
      have hm₀0 : (0:ℝ) < m₀ := by exact_mod_cast hm₀1
      have hm₀1' : (1:ℝ) ≤ m₀ := by exact_mod_cast hm₀1
      have hm₀T : (m₀:ℝ) ≤ T := (show (m₀:ℝ) ≤ N by exact_mod_cast hm₀N).trans hNT
      have hdm1 : 1 ≤ d * m₀ := Nat.mul_pos hd1 hm₀1
      obtain ⟨hWb, hWv, -⟩ := hWt (d * m₀) hdm1
      have hdm0 : (0:ℝ) < ((d * m₀ : ℕ) : ℝ) := by exact_mod_cast hdm1
      have hmask1 : 1 ≤ d * m₀ * Dm := Nat.mul_pos hdm1 hDm1
      have hmaskT : ((d * m₀ * Dm : ℕ) : ℝ) ≤ T ^ 3 := by
        push_cast
        have := mul_le_mul (mul_le_mul hdT' hm₀T (by positivity) hT0.le) hDmT (by positivity) (by positivity)
        nlinarith
      have hlo : T ^ c ≤ ((SCU.lo T θ₁ d Z m₀ : ℕ) : ℝ) :=
        hZc.trans (by exact_mod_cast le_max_left _ _)
      have hhi0 : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ T ^ h / ((d * m₀ : ℕ) : ℝ) :=
        Nat.floor_le (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)
      have hhiS : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ S / m₀ := by
        refine hhi0.trans ?_
        rw [div_le_div_iff₀ hdm0 hm₀0]
        have : (m₀:ℝ) ≤ ((d * m₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m₀ hd1
        nlinarith [Real.rpow_nonneg hT0.le h]
      have hhiT : ((SCU.hi T h d m₀ : ℕ) : ℝ) ≤ T := by
        refine hhi0.trans ((div_le_self (Real.rpow_nonneg hT0.le _) ?_).trans hThT)
        exact_mod_cast hdm1
      have hSm : S / m₀ ≤ T ^ 2 := (div_le_self hS.le hm₀1').trans hS₂
      exact hW (Wt (d * m₀)) M hM0 hWb hWv (g / d) r (d * m₀ * Dm) q ψ (S / m₀)
        (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) hgd hgdT hmask1 hmaskT (by omega) hqA hχ hlo
        hhiS hhiT (by positivity) hSm
    have hbad := SCU.bad_part hC₀ hkd (sq_nonneg _) hκ hS ψ Bset (rd v d Dm)
      (fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)
      (fun m hm => by
        have hmN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have h1 : (m:ℝ) ≤ T := (show (m:ℝ) ≤ N by exact_mod_cast hmN).trans hNT
        have h2 : T ≤ π * S := by
          have := hTS; rw [div_le_iff₀ Real.pi_pos] at this; linarith
        linarith)
    have hsumA : ∀ m₀ ∈ F, Summable (fun j => ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) *
        (1 / L : ℂ)) * SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j) :=
      fun m₀ hm₀ => (hwm₀ m₀ hm₀).1.mul_left _
    rw [tsum_congr hsplit, Summable.tsum_add (summable_sum hsumA) hbad.1,
      Summable.tsum_finsetSum hsumA]
    refine (norm_add_le _ _).trans ?_

    have hgood : ‖∑ m₀ ∈ F, ∑' j, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
        SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
          (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ 2 * K * Mb * S / L ^ (B + 2) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ m₀ ∈ F, ‖∑' j, ((if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)) *
          SCU.blk H ψ (g / d) r (d * m₀ * Dm) (Wt (d * m₀)) L (S / m₀)
            (SCU.lo T θ₁ d Z m₀) (SCU.hi T h d m₀) j‖ ≤ K * M * S / L ^ (B + 3) * (1 / m₀) := by
        intro m₀ hm₀
        have hm₀0 : (0:ℝ) < m₀ := by exact_mod_cast (Finset.mem_Icc.mp hm₀).1
        rw [tsum_mul_left, norm_mul]
        have hc' : ‖(if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0) * (1 / L : ℂ)‖ ≤ 1 / L := by
          rw [norm_mul]
          have h1 : ‖(if Nat.Coprime m₀ Dm then ψ (m₀ : ZMod q) else 0)‖ ≤ 1 := by
            split_ifs
            · exact ψ.norm_le_one _
            · simp
          have h2 : ‖(1 / L : ℂ)‖ = 1 / L := by
            rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
          rw [h2]
          calc _ ≤ 1 * (1 / L) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 1 / L := one_mul _
        calc _ ≤ (1 / L) * (K * M * (S / m₀) / L ^ (B + 1 + 1)) :=
              mul_le_mul hc' (hwm₀ m₀ hm₀).2 (norm_nonneg _) (by positivity)
          _ = K * M * S / L ^ (B + 3) * (1 / m₀) := by
              rw [show B + 3 = (B + 1 + 1) + 1 by ring, pow_succ]; field_simp; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hH : ∑ m₀ ∈ F, (1 : ℝ) / m₀ ≤ 2 * L := by
        refine (BHB.Arith.sum_Icc_one_div_le_one_add_log N).trans ?_
        have : Real.log N ≤ L := by
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
          · exact Real.log_le_log (by exact_mod_cast h0) hNT
        linarith
      have hMM : M ≤ Mb := by rw [hMb]; linarith [le_abs_self M]
      calc K * M * S / L ^ (B + 3) * ∑ m₀ ∈ F, (1 : ℝ) / m₀ ≤ K * M * S / L ^ (B + 3) * (2 * L) :=
            mul_le_mul_of_nonneg_left hH (by positivity)
        _ = 2 * K * M * S / L ^ (B + 2) := by rw [show B + 3 = B + 2 + 1 by ring, pow_succ]; field_simp
        _ ≤ 2 * K * Mb * S / L ^ (B + 2) := by gcongr

    have hbadb : ‖∑' j : ℕ, (rd BHB.MT.kap2 (g / d) r j : ℂ) * ψ (j : ZMod q) *
        ∑ m ∈ Bset, (rd v d Dm m : ℂ) * ψ (m : ZMod q) * (H (1 / S * j * m) : ℂ)‖ ≤ S / L ^ (B + 2) := by
      refine hbad.2.trans ?_
      have hC₀0 : 0 ≤ C₀ := by
        have h1 := hC₀ 0 le_rfl
        have h2 : (0 : ℝ) ≤ C₀ / (1 + 0) ^ 6 := (abs_nonneg _).trans h1
        simpa using h2
      have hBk : (1 + Real.log (g / d : ℕ)) ^ 2 ≤ (1 + L) ^ 2 := by
        have h0 := Real.log_natCast_nonneg (g / d)
        have h1 : Real.log (g / d : ℕ) ≤ L := Real.log_le_log (by exact_mod_cast hgd) hgdT
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hω : (d.primeFactors.card : ℝ) ≤ 2 * L :=
        (show (d.primeFactors.card : ℝ) ≤ Nat.log 2 d by
          exact_mod_cast D9.L3.card_primeFactors_le_log d).trans (D9.L3.natLog_le hT1.le hdT')
      have hpowT : (T ^ (c / 2))⁻¹ * L ^ (B + 11) ≤ 1 := by
        have := hpow T hTT₁
        rwa [Real.rpow_neg hT0.le] at this
      have hτZ : T ^ (c / 2) ≤ (Z : ℝ) := by
        refine le_trans ?_ hZc
        exact Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
      exact bad_final (rd v d Dm) Bset hT1 hLdef hL3 hLC hC₀0 hKd hMb0.le (sq_nonneg _) hBk hS hS₂ hNT
        (Finset.filter_subset _ _)
        (fun m hm => by
          have hmN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          have h1 : (m:ℝ) ≤ T := (show (m:ℝ) ≤ N by exact_mod_cast hmN).trans hNT
          have h2 : T ≤ π * S := by
            have := hTS; rw [div_le_iff₀ Real.pi_pos] at this; linarith
          linarith)
        (fun m _ => by
          unfold rd; split_ifs
          · exact hvb _
          · simp; linarith)
        (fun m hm hum => SCU.bad_structure hcT hT1 hRR hR'1 hd1 hdT hZ2 hθ'₁.le
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1 hum (Finset.mem_filter.mp hm).2)
        hZ1 hTc2 hτZ hsqZ hω hpowT
    calc _ ≤ 2 * K * Mb * S / L ^ (B + 2) + S / L ^ (B + 2) := add_le_add hgood hbadb
      _ = E := by rw [hE]; ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (g.divisors.card : ℝ) ≤ wt g r := by
    rw [← dtau_two]
    have h1 : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
    have h2 : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
    unfold wt
    calc dtau 2 g = dtau 2 g ^ 1 * 1 := by ring
      _ ≤ dtau 2 g ^ 16 * dtau 2 r ^ 8 :=
        mul_le_mul (pow_le_pow_right₀ h1 (by norm_num)) (one_le_pow₀ h2) zero_le_one (by positivity)
  have hE0 : 0 ≤ E := by positivity
  have hLB : L ^ B ≤ L ^ (B + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  calc (g.divisors.card : ℝ) * E ≤ wt g r * E := mul_le_mul_of_nonneg_right hcard hE0
    _ ≤ wt g r * ((2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B) := by
        refine mul_le_mul_of_nonneg_left ?_ (by unfold wt; positivity)
        rw [hE, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul hS₁ hLB (by positivity) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 2 * K * Mb + 1 by positivity)]
    _ ≤ 2 * (2 * K * Mb + 1) / L ^ B * wt g r * ((q:ℝ) * r * T) := by
        have hw : 0 ≤ wt g r := by unfold wt; positivity
        have : (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B ≤ 2 * (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [show (0:ℝ) ≤ (2 * K * Mb + 1) * ((q:ℝ)*r*T) by positivity]
        calc wt g r * ((2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B)
            ≤ wt g r * (2 * (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B) := mul_le_mul_of_nonneg_left this hw
          _ = _ := by ring

end LongDev

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SmallCond

section Src_Distinct67_WPD_LongDev_Main

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith

namespace NData
variable (D : NData)

theorem dev_long (hRH : RiemannHypothesis) (w : BHB.Weight) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN D.h R M T (a T))
    (hv : ∀ᶠ T : ℝ in atTop, ∀ n, D.v T n = if T ^ cutθ D.L.θ D.h < (n : ℝ) then a T n else 0) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖D.LinV w T - D.MainV w T‖ ≤ C * T * Real.log T := by
  have _ := hRH
  set θ := D.L.θ with hθdef
  set h := D.h with hhdef
  set θ' := thetaP θ h with hθ'def
  set θ₁ := cutθ θ h with hθ₁def
  have hθ0 : 0 < θ := D.L.hθ
  have hθ12 : θ < 1 / 2 := D.L.hθ'
  have hh1 : h < 1 := D.hh₁
  have hθθ' : θ ≤ θ' := le_thetaP θ h
  have hθ'0 : 0 < θ' := hθ0.trans_le hθθ'
  have hθ'1 : θ' < 1 / 2 := thetaP_lt hθ12 hh1
  have hh' : h - 1 / 2 ≤ θ' := le_max_right _ _
  have hθ₁ : θ₁ = (1 + 2 * θ') / 4 := rfl
  have hcut : θ' + 5 * eps θ' ≤ θ₁ := by rw [hθ₁]; unfold eps; linarith
  have hhA : h ≤ 1 - 3 * eps θ' := by unfold eps; linarith
  have hθ'θ₁ : θ' < θ₁ := by rw [hθ₁]; linarith
  have hθ₁12 : θ₁ < 1 / 2 := by rw [hθ₁]; linarith

  have ha1 : ∀ᶠ T : ℝ in atTop, LongDev.a1 D T =
      dconv (fun n => if T ^ θ₁ < (n : ℝ) then a T n else 0) BHB.MT.kap2 := by
    filter_upwards [hv] with T hT
    unfold LongDev.a1
    congr 1
    funext n
    exact hT n

  have dev_bound : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, DevSum w.h θ' T (LongDev.a1 D T) s ≤ C * T := by
    intro s hs
    have hH := adm_hside w hs
    obtain ⟨M0, T₀, j, hM0, hdev⟩ := DevSum_le_of_SCU_LCU w hθ'0 hθ'1 hs
    obtain ⟨V, c, hV, hlarge⟩ := LongDev.lcu_gen hθ'0 hθ'1 hH hcut hhA
    let n := j + c + 1
    let A := 2 * n
    let B := 2 * A + j
    obtain ⟨U, hU, hsmall⟩ := LongDev.scu_gen hθ'0 hθ'θ₁ hθ₁12 hh1 hH R M a ha A B
    have hε : 0 < eps θ' := by unfold eps; linarith
    obtain ⟨T₁, _, hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε n
    have hM := D.hM.1
    refine ⟨M0 * (U + 2 * (V * D.M)), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T₀,
      eventually_ge_atTop T₁, eventually_ge_atTop 2, hlarge, hsmall, ha1, hv] with
      T he ht hT₁ hT2 hl hs' ha1T hvT
    let L := Real.log T
    have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
    have hL : 1 ≤ L := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
    have hL₀ : 0 < L := by linarith
    have hT1 : 1 ≤ T := by linarith

    have hv0 : D.v T 0 = 0 := LongDev.v_zero D hT2
    have hvb : ∀ m, |D.v T m| ≤ D.M := D.hM.2 T hT2
    have hlow : SuppGt (T ^ θ₁) (D.v T) := by
      intro m hm
      rw [hvT m, if_neg (not_lt.mpr hm)]
    have hup : SuppLe (T ^ h) (D.v T) := by
      intro m hm
      by_contra hne
      have hmem : m ∈ D.S T := by
        by_contra hS
        exact hne (D.hv T m hS)
      have := BHB.Red.le_of_mem_Krange hT0.le (D.hS T hT2 hmem)
      linarith
    have hlT := hl (D.v T) D.M hM hv0 hvb hlow hup
    have hsT : SCU θ' (hside w.h s) T A (LongDev.a1 D T) (U / L ^ B) := by
      rw [ha1T]; exact hs'
    have hdb : DB (2 + 2) (D.M * 1) (LongDev.a1 D T) :=
      (LongDev.DB_v D hT2).dconv D9.LongDevAux.DB_kap2 hM (by norm_num)
    have hA : 1 ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
    have he' := hdev T ht _ _ _ A (U / L ^ B) (V * D.M * L ^ c) hdb hA (by positivity)
      (by positivity) hsT hlT
    apply he'.trans
    have hxp : L ^ (2 * (A : ℝ)) = L ^ (2 * A) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have hxn : L ^ (-((A : ℝ) / 2)) = (L ^ n)⁻¹ := by
      rw [Real.rpow_neg hL₀.le, show (A : ℝ) / 2 = n by dsimp [A]; push_cast; ring, Real.rpow_natCast]
    have he₁ : L ^ j * (U / L ^ B * L ^ (2 * A)) = U := by
      dsimp only [B]; rw [pow_add]; field_simp
    have he₂ : L ^ j * (V * D.M * L ^ c * (L ^ n)⁻¹) = V * D.M / L := by
      dsimp only [n]; rw [pow_succ, pow_add]; field_simp
    have he₃ : L ^ j * (V * D.M * L ^ c * (T ^ (-eps θ') * L)) = V * D.M * (T ^ (-eps θ') * L ^ n) := by
      dsimp only [n]; rw [pow_succ, pow_add]; ring
    change M0 * T * L ^ j * (U / L ^ B * L ^ (2 * (A : ℝ)) +
      V * D.M * L ^ c * (L ^ (-((A : ℝ) / 2)) + T ^ (-eps θ') * L)) ≤ _
    rw [hxp, hxn]
    have hVM : 0 ≤ V * D.M := by positivity
    calc
      _ = M0 * T * (L ^ j * (U / L ^ B * L ^ (2 * A)) + L ^ j * (V * D.M * L ^ c * (L ^ n)⁻¹) +
            L ^ j * (V * D.M * L ^ c * (T ^ (-eps θ') * L))) := by ring
      _ = M0 * T * (U + V * D.M / L + V * D.M * (T ^ (-eps θ') * L ^ n)) := by rw [he₁, he₂, he₃]
      _ ≤ M0 * T * (U + V * D.M + V * D.M) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (le_refl U) (div_le_self hVM hL))
          (mul_le_of_le_one_right hVM (hpow T hT₁))) (by positivity)
      _ = _ := by ring
  obtain ⟨C₁, hC₁, h₁⟩ := dev_bound 1 (Or.inl rfl)
  obtain ⟨C₂, hC₂, h₂⟩ := dev_bound (-1) (Or.inr rfl)
  obtain ⟨C₃, hC₃, h₃⟩ := LongDev.log_part D w
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop 2] with T h1 h2 h3 he hT2
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 < T := by linarith
  rw [LongDev.LinV_sub_MainV_eq D w hT2]
  have hA : ‖∑ k ∈ Krange θ T, ((D.L.b T k / k : ℝ) : ℂ) *
      (Dev w.h T (LongDev.a1 D T) k 1 + Dev w.h T (LongDev.a1 D T) k (-1))‖ ≤
      DevSum w.h θ' T (LongDev.a1 D T) 1 + DevSum w.h θ' T (LongDev.a1 D T) (-1) := by
    unfold DevSum
    rw [← Finset.sum_add_distrib]
    have hsub : Krange θ T ⊆ Krange θ' T := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_Icc.mpr ⟨hk1, hk2.trans (Nat.floor_mono ?_)⟩
      exact Real.rpow_le_rpow_of_exponent_le hT1.le hθθ'
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity))
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (BHB.Arith.Asm.mem_Krange hk).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_add]
    have hb : |D.L.b T k / k| ≤ 1 / k := by
      rw [abs_div, abs_of_pos hk0]
      exact div_le_div_of_nonneg_right (LongDev.abs_bcoef_le D hT1 hk) hk0.le
    exact mul_le_mul hb (norm_add_le _ _) (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  have hCT : (C₁ + C₂ + C₃) * T ≤ (C₁ + C₂ + C₃) * T * Real.log T :=
    le_mul_of_one_le_right (by positivity) hL
  linarith [hA]

end NData

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_Main

section Src_Distinct67_WPD_Asm_Flat

open Filter
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD

namespace Flat

def g (u : ℕ → ℝ) (p j : ℕ) : ℝ := if j = 0 then 1 else u p / (p : ℝ) ^ j

theorem g_nonneg (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p) (p j : ℕ) : 0 ≤ g u p j := by
  unfold g; split_ifs
  · exact zero_le_one
  · exact div_nonneg (hu p) (by positivity)

theorem term_eq (u : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ} (hP : n.primeFactors ⊆ P) :
    (∏ p ∈ n.primeFactors, u p) / n = ∏ p ∈ P, g u p (n.factorization p) := by
  rw [← Finset.prod_subset hP]
  · have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
      push_cast; rfl
    rw [hn', ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold g
    rw [if_neg]
    exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))).ne'
  · intro p _ hp
    unfold g
    rw [if_pos]
    exact Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hp)

theorem euler_le (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n ≤
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ∑ j ∈ Finset.range (N + 1), g u p j := by
  set P := (Finset.Icc 1 N).filter Nat.Prime
  rw [← Finset.prod_coe_sort P, Finset.prod_univ_sum]
  have hPf : ∀ n ∈ Finset.Icc 1 N, n.primeFactors ⊆ P := by
    intro n hn p hp
    have hn' := Finset.mem_Icc.mp hn
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_lt.le, hpn.trans hn'.2⟩, hpp⟩
  set φ : ℕ → (P → ℕ) := fun n i => n.factorization i
  have hφ : ∀ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n = ∏ i : P, g u i (φ n i) := by
    intro n hn
    rw [term_eq u (by have := (Finset.mem_Icc.mp hn).1; omega) (hPf n hn), ← Finset.prod_coe_sort P]
  rw [Finset.sum_congr rfl hφ]
  have hinj : Set.InjOn φ (Finset.Icc 1 N : Set ℕ) := by
    intro n₁ h₁ n₂ h₂ he
    have h₁' := Finset.mem_Icc.mp h₁
    have h₂' := Finset.mem_Icc.mp h₂
    refine Nat.eq_of_factorization_eq (by omega) (by omega) fun p => ?_
    by_cases hp : p ∈ P
    · exact congrFun he ⟨p, hp⟩
    · have z : ∀ n ∈ Finset.Icc 1 N, n.factorization p = 0 := by
        intro n hn
        by_contra hz
        have hpf : p ∈ n.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hz
        exact hp (hPf n hn hpf)
      rw [z n₁ h₁, z n₂ h₂]
  have himg : (Finset.Icc 1 N).image φ ⊆ Fintype.piFinset fun _ : P => Finset.range (N + 1) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    rw [Fintype.mem_piFinset]
    intro i
    have hn' := Finset.mem_Icc.mp hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.factorization_lt _ (by omega)).le.trans hn'.2))
  calc ∑ n ∈ Finset.Icc 1 N, ∏ i : P, g u i (φ n i)
      = ∑ x ∈ (Finset.Icc 1 N).image φ, ∏ i : P, g u i (x i) :=
        (Finset.sum_image (f := fun x : P → ℕ => ∏ i : P, g u i (x i)) hinj).symm
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : P => Finset.range (N + 1)), ∏ i : P, g u i (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun x _ _ =>
          Finset.prod_nonneg fun i _ => g_nonneg u hu _ _

theorem sum_g_le (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), g u p j ≤ 1 + 2 * u p / p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set r : ℝ := 1 / p
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [div_lt_one hp0]; linarith
  have hr2 : r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
  rw [Finset.sum_range_succ']
  have hshift : ∑ j ∈ Finset.range N, g u p (j + 1) = u p / p * ∑ j ∈ Finset.range N, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold g
    rw [if_neg (Nat.succ_ne_zero j), pow_succ]
    simp only [r, one_div, inv_pow]
    field_simp
  rw [hshift]
  have hgeo : ∑ j ∈ Finset.range N, r ^ j ≤ 2 := by
    calc ∑ j ∈ Finset.range N, r ^ j ≤ ∑' j, r ^ j :=
          Summable.sum_le_tsum _ (fun j _ => pow_nonneg hr0 j) (summable_geometric_of_lt_one hr0 hr1)
      _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
      _ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hu0 : 0 ≤ u p / p := div_nonneg (hu p) hp0.le
  have : u p / p * ∑ j ∈ Finset.range N, r ^ j ≤ u p / p * 2 := mul_le_mul_of_nonneg_left hgeo hu0
  have hg0 : g u p 0 = 1 := by unfold g; rw [if_pos rfl]
  rw [hg0]
  linarith [show u p / p * 2 = 2 * u p / p by ring]

def Cflat : ℝ := Real.exp (2 + 2 * (Real.log 4 + 4) / Real.log 2)

theorem flat_bound {T : ℝ} (hT : 2 ≤ T) (S : Finset ℕ) (c : ℕ → ℝ) (M : ℝ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ T) (hc : ∀ n ∈ S, |c n| ≤ M * ∏ p ∈ n.primeFactors, un T p) :
    ∑ n ∈ S, |c n| / n ≤ |M| * Cflat := by
  have hT1 : 1 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT1
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u : ℕ → ℝ := fun p => un T p
  have hu : ∀ p, 0 ≤ u p := fun p => div_nonneg (Real.log_natCast_nonneg p) hL.le
  set N := ⌊T⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hSN : S ⊆ Finset.Icc 1 N := fun n hn =>
    Finset.mem_Icc.mpr ⟨(hS n hn).1, Nat.le_floor (hS n hn).2⟩
  have hprod_nonneg : ∀ n : ℕ, 0 ≤ ∏ p ∈ n.primeFactors, u p := fun n => Finset.prod_nonneg fun p _ => hu p

  have step1 : ∑ n ∈ S, |c n| / n ≤ |M| * ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ S, |c n| / n ≤ ∑ n ∈ S, |M| * ((∏ p ∈ n.primeFactors, u p) / n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
          exact (hc n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (hprod_nonneg n))
      _ ≤ ∑ n ∈ Finset.Icc 1 N, |M| * ((∏ p ∈ n.primeFactors, u p) / n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSN fun n _ _ =>
            mul_nonneg (abs_nonneg _) (div_nonneg (hprod_nonneg n) (Nat.cast_nonneg n))

  set P := (Finset.Icc 1 N).filter Nat.Prime
  have step2 : ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n ≤
      Real.exp (∑ p ∈ P, 2 * u p / p) := by
    refine (euler_le u hu N).trans ?_
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun j _ => g_nonneg u hu p j) fun p hp => ?_
    refine (sum_g_le u hu (Finset.mem_filter.mp hp).2 N).trans ?_
    have := Real.add_one_le_exp (2 * u p / p)
    linarith

  have step3 : ∑ p ∈ P, 2 * u p / p ≤ 2 + 2 * (Real.log 4 + 4) / Real.log 2 := by
    have hM := Zeta23.Cheb.mertensFirst (x := (N : ℝ)) (by exact_mod_cast hN1)
    rw [Nat.floor_natCast] at hM
    have hM' : ∑ n ∈ Finset.Ioc 0 N, Λ n / n ≤ Real.log N + (Real.log 4 + 4) := by
      have := (abs_le.mp hM).2; linarith
    have hlogN : Real.log N ≤ Real.log T :=
      Real.log_le_log (by exact_mod_cast hN1) hNT
    have hsub : ∑ p ∈ P, Λ p / p ≤ ∑ n ∈ Finset.Ioc 0 N, Λ n / n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_
      · intro p hp
        have h := Finset.mem_filter.mp hp
        exact Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp h.1).1; omega, (Finset.mem_Icc.mp h.1).2⟩
      · have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
    have heq : ∑ p ∈ P, 2 * u p / p = 2 / Real.log T * ∑ p ∈ P, Λ p / p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      simp only [u, un]
      field_simp
    rw [heq]
    have h1 : ∑ p ∈ P, Λ p / p ≤ Real.log T + (Real.log 4 + 4) := by linarith
    have h4 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4); linarith
    calc 2 / Real.log T * ∑ p ∈ P, Λ p / p ≤ 2 / Real.log T * (Real.log T + (Real.log 4 + 4)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 + 2 * (Real.log 4 + 4) / Real.log T := by field_simp
      _ ≤ 2 + 2 * (Real.log 4 + 4) / Real.log 2 := by
          have := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h4) hl2 hL2
          linarith
  calc ∑ n ∈ S, |c n| / n ≤ |M| * ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n := step1
    _ ≤ |M| * Real.exp (∑ p ∈ P, 2 * u p / p) := mul_le_mul_of_nonneg_left step2 (abs_nonneg _)
    _ ≤ |M| * Cflat := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr step3) (abs_nonneg _)

theorem card_divisors_le {T : ℝ} (hT : 2 ≤ T) {n R : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T)
    (hR : n.primeFactors.card ≤ R) :
    (n.divisors.card : ℝ) ≤ 2 ^ R * (1 + Real.log T) ^ R := by
  have hn0 : n ≠ 0 := by omega
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  rw [Nat.card_divisors hn0]
  push_cast
  have hfac : ∀ p ∈ n.primeFactors, ((n.factorization p : ℕ) : ℝ) + 1 ≤ 2 * (1 + Real.log T) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : ((p ^ n.factorization p : ℕ) : ℝ) ≤ T :=
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hdvd)).trans hnT
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hlog : (n.factorization p : ℝ) * Real.log 2 ≤ Real.log T := by
      have h1 : (n.factorization p : ℝ) * Real.log 2 ≤ (n.factorization p : ℝ) * Real.log p :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hp2) (Nat.cast_nonneg _)
      have h2 : (n.factorization p : ℝ) * Real.log p = Real.log ((p ^ n.factorization p : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have h3 : Real.log ((p ^ n.factorization p : ℕ) : ℝ) ≤ Real.log T :=
        Real.log_le_log (by have : 0 < p ^ n.factorization p := pow_pos hpp.pos _; exact_mod_cast this) hle
      linarith
    have hv0 : (0 : ℝ) ≤ n.factorization p := Nat.cast_nonneg _
    nlinarith
  have hbase : (1 : ℝ) ≤ 2 * (1 + Real.log T) := by linarith
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℕ) + 1 : ℝ)
      ≤ ∏ _p ∈ n.primeFactors, 2 * (1 + Real.log T) :=
        Finset.prod_le_prod (fun p _ => by positivity) hfac
    _ = (2 * (1 + Real.log T)) ^ n.primeFactors.card := Finset.prod_const _
    _ ≤ (2 * (1 + Real.log T)) ^ R := pow_le_pow_right₀ hbase hR
    _ = 2 ^ R * (1 + Real.log T) ^ R := by rw [mul_pow]

end Flat

end Distinct67.WPD
end
end Src_Distinct67_WPD_Asm_Flat

section Src_Distinct67_WPD_Asm_Build

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace Asm

theorem poly_contDiff (P : Polynomial ℝ) : ContDiff ℝ 1 (fun x => P.eval x) := by
  rw [show (fun x => P.eval x) = fun x => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i from
    funext fun x => Polynomial.eval_eq_sum_range x]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

def molData (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) : LowBand.Data where
  P := fun x => P.eval x
  f := fun _ => 0
  θ := θ
  s₀ := θ
  hP := poly_contDiff P
  hf := contDiff_const
  hθ := hθ
  hθ' := hθ'
  hs := hθ
  hs' := hθ'

theorem un_mem {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) :
    0 ≤ un T k ∧ un T k ≤ θ := by
  have hL := Real.log_pos hT
  obtain ⟨hk1, hkT⟩ := BHB.Arith.Asm.mem_Krange hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  refine ⟨div_nonneg (Real.log_natCast_nonneg k) hL.le, ?_⟩
  rw [un, div_le_iff₀ hL]
  have := Real.log_le_log hk0 hkT
  rwa [Real.log_rpow (by linarith)] at this

theorem molCoef_eq_b (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {T : ℝ} (hT : 1 < T)
    {k : ℕ} (hk : k ∈ Krange θ T) : molCoef P θ T k = (molData P hθ hθ').b T k := by
  obtain ⟨h0, h1⟩ := un_mem hθ hT hk
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hT0 : 0 < T := by linarith
  have hL := Real.log_pos hT
  show (ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k) =
    (ArithmeticFunction.moebius k : ℝ) * P.eval (Real.log (ymol θ T / k) / Real.log (ymol θ T))
  rw [Ptilde, if_pos ⟨h0, h1⟩]
  congr 2
  rw [ymol, Real.log_div (Real.rpow_pos_of_pos hT0 _).ne' hk0.ne', Real.log_rpow hT0, un]
  field_simp

theorem molCoef_eq_zero (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) {T : ℝ} (hT : 1 < T) {k : ℕ}
    (hk : k ∉ Krange θ T) : molCoef P θ T k = 0 := by
  unfold molCoef
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  · have hkT : T ^ θ < k := by
      by_contra hle
      push Not at hle
      exact hk (Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor (by simpa [ymol] using hle)⟩)
    have hL := Real.log_pos hT
    have hT0 : 0 < T := by linarith
    have hu : θ < un T k := by
      rw [un, lt_div_iff₀ hL]
      have := Real.log_lt_log (Real.rpow_pos_of_pos hT0 _) hkT
      rwa [Real.log_rpow hT0] at this
    rw [Ptilde, if_neg (fun h => by linarith [h.2]), mul_zero]

theorem prod_un_le {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T) :
    0 ≤ ∏ p ∈ n.primeFactors, un T p ∧ ∏ p ∈ n.primeFactors, un T p ≤ 1 := by
  have hL := Real.log_pos hT
  have hp : ∀ p ∈ n.primeFactors, 0 ≤ un T p ∧ un T p ≤ 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    refine ⟨div_nonneg (Real.log_natCast_nonneg p) hL.le, ?_⟩
    rw [un, div_le_one hL]
    exact Real.log_le_log (by exact_mod_cast hpp.pos) ((Nat.cast_le.mpr hpn).trans hnT)
  exact ⟨Finset.prod_nonneg fun p h => (hp p h).1, Finset.prod_le_one₀ (fun p h => (hp p h).1) fun p h => (hp p h).2⟩

open Classical in

def supp (h : ℝ) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ) (len : ℝ) (side : ℝ → ℕ → Prop) (T : ℝ) : Finset ℕ :=
  (Krange len T).filter fun n => CondN h R M T (a T) ∧ a T n ≠ 0 ∧ n.primeFactors.card ≤ R ∧ side T n

open Classical in

def coef (h : ℝ) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ) (len : ℝ) (side : ℝ → ℕ → Prop) (T : ℝ) (n : ℕ) : ℝ :=
  if n ∈ supp h R M a len side T then a T n else 0

open Classical in

def numData (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x| ≤ 1) (h : ℝ) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (len : ℝ) (hl0 : 0 < len) (hl1 : len < 1) (side : ℝ → ℕ → Prop) : NData where
  L := molData P hθ hθ'
  hPb := hPb
  S := supp h R M a len side
  v := coef h R M a len side
  h := len
  hh := hl0
  hh₁ := hl1
  hS := fun T _ => Finset.filter_subset _ _
  hv := fun T n hn => by unfold coef; rw [if_neg hn]
  M := |M|
  hM := by
    refine ⟨abs_nonneg _, fun T hT n => ?_⟩
    unfold coef
    split_ifs with hn
    · have hmem := Finset.mem_filter.mp hn
      have hT1 : 1 < T := by linarith
      have hn1 := BHB.Red.one_le_of_mem_Krange hmem.1
      have hnT : (n : ℝ) ≤ T := (BHB.Red.le_of_mem_Krange (by linarith) hmem.1).trans
        ((Real.rpow_le_rpow_of_exponent_le hT1.le hl1.le).trans_eq (Real.rpow_one T))
      obtain ⟨h0, h1⟩ := prod_un_le hT1 hn1 hnT
      calc |a T n| ≤ M * ∏ p ∈ n.primeFactors, un T p := hmem.2.1.bdd n
        _ ≤ |M| * ∏ p ∈ n.primeFactors, un T p := mul_le_mul_of_nonneg_right (le_abs_self M) h0
        _ ≤ |M| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |M| := mul_one _
    · simp
  hτ := by
    refine ⟨R, 2 ^ R, fun T hT n hn => ?_⟩
    have hmem := Finset.mem_filter.mp hn
    have hT1 : 1 < T := by linarith
    have hnT : (n : ℝ) ≤ T := (BHB.Red.le_of_mem_Krange (by linarith) hmem.1).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1.le hl1.le).trans_eq (Real.rpow_one T))
    exact Flat.card_divisors_le hT (BHB.Red.one_le_of_mem_Krange hmem.1) hnT hmem.2.2.2.1
  hsum := by
    refine ⟨|M| * Flat.Cflat, 2, fun T hT => ?_⟩
    have hT1 : 1 < T := by linarith
    refine Flat.flat_bound hT _ _ M (fun n hn => ?_) (fun n hn => ?_)
    · have hmem := Finset.mem_filter.mp hn
      exact ⟨BHB.Red.one_le_of_mem_Krange hmem.1, (BHB.Red.le_of_mem_Krange (by linarith) hmem.1).trans
        ((Real.rpow_le_rpow_of_exponent_le hT1.le hl1.le).trans_eq (Real.rpow_one T))⟩
    · have hmem := Finset.mem_filter.mp hn
      unfold coef
      rw [if_pos hn]
      exact hmem.2.1.bdd n

end Asm

end Distinct67.WPD
end
end Src_Distinct67_WPD_Asm_Build

section Src_Distinct67_WPD_Asm_Main

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace Asm

theorem summable_cross (hRH : RiemannHypothesis) (w : BHB.Weight) (L : LowBand.Data) {T : ℝ} (hT : 2 ≤ T)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (deriv riemannZeta ρ * BmolP L.P L.θ T ρ * (starRingEnd ℂ) (D9.dirPoly S c ρ)) *
        (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  obtain ⟨C, hC⟩ := BHB.Red.norm_deriv_zeta_le
  refine BHB.Red.summable_zsum_of_poly w hT
    (F := fun s => deriv riemannZeta s * BmolP L.P L.θ T s * (starRingEnd ℂ) (D9.dirPoly S c s))
    (M := C * ((∑ k ∈ Krange L.θ T, |bcoefP L.P L.θ T k|) * ∑ n ∈ S, |c n|)) 1 fun ρ => ?_
  have hρ := BHB.Red.zero_eq hRH ρ
  have h := hC (ρ : ℂ).im
  rw [← hρ] at h
  have hB : ‖BmolP L.P L.θ T ρ‖ ≤ ∑ k ∈ Krange L.θ T, |bcoefP L.P L.θ T k| := by
    unfold BmolP
    rw [hρ]
    exact D9.AsmAux.norm_dir_le _ _ _
  have hA : ‖D9.dirPoly S c ρ‖ ≤ ∑ n ∈ S, |c n| := by
    unfold D9.dirPoly
    rw [hρ]
    exact D9.AsmAux.norm_dir_le _ _ _
  have hC0 : 0 ≤ C * (1 + |(ρ : ℂ).im|) := (norm_nonneg _).trans h
  show ‖deriv riemannZeta ρ * BmolP L.P L.θ T ρ * (starRingEnd ℂ) (D9.dirPoly S c ρ)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_conj, pow_one]
  calc ‖deriv riemannZeta ρ‖ * ‖BmolP L.P L.θ T ρ‖ * ‖D9.dirPoly S c ρ‖
      ≤ C * (1 + |(ρ : ℂ).im|) * (∑ k ∈ Krange L.θ T, |bcoefP L.P L.θ T k|) * ∑ n ∈ S, |c n| :=
        mul_le_mul (mul_le_mul h hB (norm_nonneg _) hC0) hA (norm_nonneg _)
          (mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ = C * ((∑ k ∈ Krange L.θ T, |bcoefP L.P L.θ T k|) * ∑ n ∈ S, |c n|) * (1 + |(ρ : ℂ).im|) := by
        ring

def mainOf (D : NData) (T : ℝ) : ℝ :=
  ∑ n ∈ D.S T, D.v T n / n * ∑ k ∈ Krange D.L.θ T, D.L.b T k * ckn T k n

theorem part_bound (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) (D : NData) (R : ℕ)
    (hR : ∀ᶠ T : ℝ in atTop, ∀ n ∈ D.S T, n.primeFactors.card ≤ R) {C1 C2 : ℝ}
    (h1 : ∀ᶠ T in atTop, ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C1 * T * Real.log T)
    (h2 : ∀ᶠ T in atTop, ‖D.LinV w T - D.MainV w T‖ ≤ C2 * T * Real.log T) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖D.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf D T : ℝ) : ℂ)‖ ≤ C * T * Real.log T := by
  obtain ⟨C3, η3, T3, hη3, h3⟩ := D.MainV_approx_Phi w β hβ
  obtain ⟨C4, h4⟩ := D.main_ident w β R hR
  refine ⟨C1 + C2 + |C3| + C4, ?_⟩
  filter_upwards [h1, h2, h4, eventually_ge_atTop (max T3 3)] with T e1 e2 e4 hT
  have hT3 : T ≥ T3 := le_trans (le_max_left _ _) hT
  have hT0 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have e3 := h3 T hT3
  have e3' : C3 * T ^ (1 - η3) ≤ |C3| * T * Real.log T := D9.AsmAux.rpow_le_TL hη3 hT0
  rw [D.LinVp_eq_LinV w (by linarith)] at e1
  have key : D.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf D T : ℝ) : ℂ) =
      (D.ZV w T - (D.LinV w T - D.Gdiag w T + D.Forw w T)) + (D.LinV w T - D.MainV w T) +
        (D.MainV w T - ((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ)) +
        (((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ) - D.Gdiag w T + D.Forw w T -
          ((w.kap1 * (T / (2 * π)) * mainOf D T : ℝ) : ℂ)) := by ring
  rw [key]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_
  have e4' := e4
  unfold mainOf
  linarith

def sideS : ℝ → ℕ → Prop := fun _ _ => True
def sideL (θ₁ : ℝ) : ℝ → ℕ → Prop := fun T n => T ^ θ₁ < (n : ℝ)

theorem coef_split {h θ₁ : ℝ} {R : ℕ} {M : ℝ} {a : ℝ → ℕ → ℝ} {T : ℝ} (hT : 1 ≤ T)
    (hc : CondN h R M T (a T)) (n : ℕ) :
    a T n = coef h R M a θ₁ sideS T n + coef h R M a h (sideL θ₁) T n := by
  classical
  unfold coef supp
  by_cases ha : a T n = 0
  · simp [ha]
  · obtain ⟨hn1, hnT, hR⟩ := hc.supp n ha
    by_cases hs : (n : ℝ) ≤ T ^ θ₁
    · have m1 : n ∈ (Krange θ₁ T).filter fun n =>
          CondN h R M T (a T) ∧ a T n ≠ 0 ∧ n.primeFactors.card ≤ R ∧ sideS T n :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (by simpa [ymol] using hs)⟩,
          hc, ha, hR, trivial⟩
      have m2 : n ∉ (Krange h T).filter fun n =>
          CondN h R M T (a T) ∧ a T n ≠ 0 ∧ n.primeFactors.card ≤ R ∧ sideL θ₁ T n := by
        intro hm
        have := (Finset.mem_filter.mp hm).2.2.2.2
        exact absurd hs (not_le.mpr this)
      rw [if_pos m1, if_neg m2, add_zero]
    · push Not at hs
      have m1 : n ∉ (Krange θ₁ T).filter fun n =>
          CondN h R M T (a T) ∧ a T n ≠ 0 ∧ n.primeFactors.card ≤ R ∧ sideS T n := by
        intro hm
        have := BHB.Red.le_of_mem_Krange (by linarith) (Finset.mem_filter.mp hm).1
        linarith
      have m2 : n ∈ (Krange h T).filter fun n =>
          CondN h R M T (a T) ∧ a T n ≠ 0 ∧ n.primeFactors.card ≤ R ∧ sideL θ₁ T n :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (by simpa [ymol] using hnT)⟩,
          hc, ha, hR, hs⟩
      rw [if_neg m1, if_pos m2, zero_add]

theorem supp_sub {h len : ℝ} {R : ℕ} {M : ℝ} {a : ℝ → ℕ → ℝ} {side : ℝ → ℕ → Prop} {T : ℝ}
    (hc : CondN h R M T (a T)) : supp h R M a len side T ⊆ Krange h T := by
  classical
  intro n hn
  have hm := Finset.mem_filter.mp hn
  obtain ⟨hn1, hnT, _⟩ := hc.supp n hm.2.2.1
  exact Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (by simpa [ymol] using hnT)⟩

theorem mixed_core (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ)
    (hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x| ≤ 1)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℂ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (detector P θ T z * star (Xpoly (a T) z))) v ∧
      ‖v - ((w.kap1 * MM T (molCoef P θ T) (a T) * TMA.Dsc T : ℝ) : ℂ)‖ ≤ ε * TMA.Dsc T := by
  intro ε hε
  classical
  set θ₁ := cutθ θ h with hθ₁
  have hθθ₁ : θ < θ₁ := lt_cutθ hθ' hh'
  have hθ₁h : θ₁ < 1 / 2 := cutθ_lt hθ' hh'
  have hθ₁0 : 0 < θ₁ := hθ.trans hθθ₁
  set Ds := numData P hθ hθ' hPb h R M a θ₁ hθ₁0 (by linarith) sideS with hDs
  set Dl := numData P hθ hθ' hPb h R M a h hh hh' (sideL θ₁) with hDl
  obtain ⟨β, hβ⟩ := LowBand.smooth_sums hRH w
  have hRs : ∀ D : NData, D = Ds ∨ D = Dl → ∀ᶠ T : ℝ in atTop, ∀ n ∈ D.S T, n.primeFactors.card ≤ R := by
    rintro D (rfl | rfl) <;>
    exact Eventually.of_forall fun T n hn => (Finset.mem_filter.mp hn).2.2.2.1

  obtain ⟨Cs, hCs⟩ : ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖Ds.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf Ds T : ℝ) : ℂ)‖ ≤ C * T * Real.log T := by
    have hD : Ds.h < 1 / 2 := hθ₁h
    obtain ⟨C1, η1, T1, hη1, h1⟩ := Ds.reduction_short hRH w hD
    obtain ⟨C2, T2, h2⟩ := Ds.dev_short w hD
    refine part_bound w β hβ Ds R (hRs Ds (Or.inl rfl)) (C1 := |C1|) (C2 := |C2|) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max T1 3)] with T hT
      exact (h1 T (le_trans (le_max_left _ _) hT)).trans
        (D9.AsmAux.rpow_le_TL hη1 (le_trans (le_max_right _ _) hT))
    · filter_upwards [eventually_ge_atTop (max T2 3)] with T hT
      exact (h2 T (le_trans (le_max_left _ _) hT)).trans
        (D9.AsmAux.lin_le_TL (le_trans (le_max_right _ _) hT))

  obtain ⟨Cl, hCl⟩ : ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖Dl.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf Dl T : ℝ) : ℂ)‖ ≤ C * T * Real.log T := by
    have hlow : ∀ᶠ T in atTop, ∀ n ∈ Dl.S T, T ^ Dl.L.θ < (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with T hT n hn
      have hs : T ^ θ₁ < (n : ℝ) := (Finset.mem_filter.mp hn).2.2.2.2
      exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hT hθθ₁.le) hs
    obtain ⟨C1, h1⟩ := Dl.reduction_long hRH w hlow
    have hv : ∀ᶠ T : ℝ in atTop, ∀ n, Dl.v T n = if T ^ cutθ Dl.L.θ Dl.h < (n : ℝ) then a T n else 0 := by
      filter_upwards [ha, eventually_ge_atTop 1] with T hc hT n
      show coef h R M a h (sideL θ₁) T n = if T ^ θ₁ < (n : ℝ) then a T n else 0
      have hsplit := coef_split (θ₁ := θ₁) hT hc n
      split_ifs with hs
      · have h0 : coef h R M a θ₁ sideS T n = 0 := by
          unfold coef
          rw [if_neg]
          intro hm
          have := BHB.Red.le_of_mem_Krange (by linarith) (Finset.mem_filter.mp hm).1
          linarith
        linarith
      · unfold coef
        rw [if_neg]
        intro hm
        exact hs (Finset.mem_filter.mp hm).2.2.2.2
    obtain ⟨C2, h2⟩ := Dl.dev_long hRH w R M a ha hv
    exact part_bound w β hβ Dl R (hRs Dl (Or.inr rfl)) h1 h2

  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (2 * π * (|Cs| + |Cl|) / ε)
  filter_upwards [hCs, hCl, ha, hlog, eventually_ge_atTop 3] with T es el hc hL hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hL0 : 0 < Real.log T := Real.log_pos hT1
  have hπ : 0 < 2 * π := by positivity
  set L := Real.log T
  set B : ℂ → ℂ := fun s => BmolP Ds.L.P Ds.L.θ T s

  have hX : ∀ s : ℂ, Xpoly (a T) s = Ds.V T s + Dl.V T s := by
    intro s
    have hfin : ∀ D : NData, D = Ds ∨ D = Dl → Summable fun n : ℕ => (D.v T n : ℂ) * (n : ℂ) ^ (-s) := by
      intro D _
      exact summable_of_ne_finset_zero (s := D.S T) fun n hn => by rw [D.hv T n hn]; simp
    have e1 : (∑' n : ℕ, (Ds.v T n : ℂ) * (n : ℂ) ^ (-s)) = ∑ n ∈ Ds.S T, (Ds.v T n : ℂ) * (n : ℂ) ^ (-s) :=
      tsum_eq_sum (fun n hn => by rw [Ds.hv T n hn]; simp)
    have e2 : (∑' n : ℕ, (Dl.v T n : ℂ) * (n : ℂ) ^ (-s)) = ∑ n ∈ Dl.S T, (Dl.v T n : ℂ) * (n : ℂ) ^ (-s) :=
      tsum_eq_sum (fun n hn => by rw [Dl.hv T n hn]; simp)
    unfold Xpoly NData.V D9.dirPoly
    rw [← e1, ← e2, ← (hfin Ds (Or.inl rfl)).tsum_add (hfin Dl (Or.inr rfl))]
    refine tsum_congr fun n => ?_
    rw [coef_split (θ₁ := θ₁) hT1.le hc n]
    show ((coef h R M a θ₁ sideS T n + coef h R M a h (sideL θ₁) T n : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
      (coef h R M a θ₁ sideS T n : ℂ) * (n : ℂ) ^ (-s) + (coef h R M a h (sideL θ₁) T n : ℂ) * (n : ℂ) ^ (-s)
    push_cast; ring

  have hss := summable_cross hRH w Ds.L hT2 (Ds.S T) (Ds.v T)
  have hsl := summable_cross hRH w Dl.L hT2 (Dl.S T) (Dl.v T)
  refine ⟨(Ds.ZV w T + Dl.ZV w T) / (L : ℂ), ?_, ?_⟩
  · have hsum := (hss.hasSum.add hsl.hasSum).div_const (L : ℂ)
    have hfun : (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (detector P θ T z * star (Xpoly (a T) z))) =
        fun z : Zeta23.zetaZeroConfig.carrier => ((Zeta23.zeroMult z : ℂ) *
          (deriv riemannZeta z * BmolP Ds.L.P Ds.L.θ T z * (starRingEnd ℂ) (D9.dirPoly (Ds.S T) (Ds.v T) z)) *
            (w.h ((z : ℂ).im / T) : ℂ) + (Zeta23.zeroMult z : ℂ) *
          (deriv riemannZeta z * BmolP Dl.L.P Dl.L.θ T z * (starRingEnd ℂ) (D9.dirPoly (Dl.S T) (Dl.v T) z)) *
            (w.h ((z : ℂ).im / T) : ℂ)) / (L : ℂ) := by
      funext z
      rw [hX z]
      unfold TMA.cw detector
      simp only [star_add]
      show ((Zeta23.zeroMult (z : ℂ) * w.h ((z : ℂ).im / T) : ℝ) : ℂ) *
        (deriv riemannZeta z * BmolP Ds.L.P Ds.L.θ T z / (L : ℂ) *
          ((starRingEnd ℂ) (Ds.V T z) + (starRingEnd ℂ) (Dl.V T z))) = _
      have hLL : Dl.L = Ds.L := rfl
      push_cast
      unfold NData.V
      rw [hLL]
      ring
    rw [hfun]
    exact hsum
  ·
    have hMM : MM T (molCoef P θ T) (a T) = L⁻¹ ^ 2 * (mainOf Ds T + mainOf Dl T) := by
      unfold MM
      congr 1
      have hinner : ∀ k : ℕ, ∑' n : ℕ, molCoef P θ T k * a T n / n * ckn T k n =
          ∑ n ∈ Krange h T, molCoef P θ T k * a T n / n * ckn T k n := by
        intro k
        refine tsum_eq_sum fun n hn => ?_
        have : a T n = 0 := by
          by_contra ha0
          obtain ⟨hn1, hnT, _⟩ := hc.supp n ha0
          exact hn (Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (by simpa [ymol] using hnT)⟩)
        rw [this]; simp
      simp_rw [hinner]
      rw [tsum_eq_sum (s := Krange θ T) (fun k hk => by
        rw [molCoef_eq_zero P hθ hT1 hk]; simp), Finset.sum_comm]
      have hb : ∀ n ∈ Krange h T, ∑ k ∈ Krange θ T, molCoef P θ T k * a T n / n * ckn T k n =
          a T n / n * ∑ k ∈ Krange θ T, (molData P hθ hθ').b T k * ckn T k n := by
        intro n _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [molCoef_eq_b P hθ hθ' hT1 hk]
        ring
      rw [Finset.sum_congr rfl hb]
      have hsplit : ∀ n ∈ Krange h T, a T n / n * ∑ k ∈ Krange θ T, (molData P hθ hθ').b T k * ckn T k n =
          Ds.v T n / n * ∑ k ∈ Krange Ds.L.θ T, Ds.L.b T k * ckn T k n +
            Dl.v T n / n * ∑ k ∈ Krange Dl.L.θ T, Dl.L.b T k * ckn T k n := by
        intro n _
        set G := ∑ k ∈ Krange θ T, (molData P hθ hθ').b T k * ckn T k n
        show a T n / n * G = coef h R M a θ₁ sideS T n / n * G + coef h R M a h (sideL θ₁) T n / n * G
        rw [coef_split (θ₁ := θ₁) hT1.le hc n]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      unfold mainOf
      congr 1
      · exact (Finset.sum_subset (supp_sub hc) fun n _ hn => by rw [Ds.hv T n hn]; simp).symm
      · exact (Finset.sum_subset (supp_sub hc) fun n _ hn => by rw [Dl.hv T n hn]; simp).symm
    rw [hMM]
    have hDsc : TMA.Dsc T = T * L / (2 * π) := rfl
    have hkey : (Ds.ZV w T + Dl.ZV w T) / (L : ℂ) -
        ((w.kap1 * (L⁻¹ ^ 2 * (mainOf Ds T + mainOf Dl T)) * TMA.Dsc T : ℝ) : ℂ) =
        ((Ds.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf Ds T : ℝ) : ℂ)) +
          (Dl.ZV w T - ((w.kap1 * (T / (2 * π)) * mainOf Dl T : ℝ) : ℂ))) / (L : ℂ) := by
      rw [hDsc]
      have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
      push_cast
      field_simp
      ring
    rw [hkey, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0, div_le_iff₀ hL0]
    have hDsc0 : TMA.Dsc T = T * L / (2 * π) := rfl
    rw [hDsc0]
    have hb := (norm_add_le _ _).trans (add_le_add es el)
    have hε' : 2 * π * (|Cs| + |Cl|) ≤ ε * L := by
      rw [div_le_iff₀ hε] at hL; linarith
    have hfin : Cs * T * L + Cl * T * L ≤ ε * (T * L / (2 * π)) * L := by
      have h1 : Cs * T * L + Cl * T * L ≤ (|Cs| + |Cl|) * T * L := by
        have := mul_le_mul_of_nonneg_right (add_le_add (le_abs_self Cs) (le_abs_self Cl))
          (mul_nonneg hT0.le hL0.le)
        nlinarith
      have h2 : (|Cs| + |Cl|) * T * L ≤ ε * (T * L / (2 * π)) * L := by
        have e : ε * (T * L / (2 * π)) * L = (ε * L) * (T * L) / (2 * π) := by ring
        rw [e, le_div_iff₀ hπ]
        have := mul_le_mul_of_nonneg_right hε' (mul_nonneg hT0.le hL0.le)
        nlinarith
      linarith
    linarith

theorem Bmol_smul (P : Polynomial ℝ) (c θ T : ℝ) (s : ℂ) :
    Bmol (Polynomial.C c * P) θ T s = (c : ℂ) * Bmol P θ T s := by
  unfold Bmol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  push_cast; ring

theorem molCoef_smul (P : Polynomial ℝ) (c θ T : ℝ) (k : ℕ) :
    molCoef (Polynomial.C c * P) θ T k = c * molCoef P θ T k := by
  unfold molCoef Ptilde
  split_ifs
  · rw [Polynomial.eval_mul, Polynomial.eval_C]; ring
  · ring

theorem MM_smul (P : Polynomial ℝ) (c θ T : ℝ) (a : ℕ → ℝ) :
    MM T (molCoef (Polynomial.C c * P) θ T) a = c * MM T (molCoef P θ T) a := by
  unfold MM
  simp_rw [molCoef_smul]
  have : ∀ k n : ℕ, c * molCoef P θ T k * a n / n * ckn T k n = c * (molCoef P θ T k * a n / n * ckn T k n) :=
    fun _ _ => by ring
  simp_rw [this, tsum_mul_left]
  ring

end Asm

theorem mixed_general_c (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℂ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (detector P θ T z * star (Xpoly (a T) z))) v ∧
      ‖v - ((w.kap1 * MM T (molCoef P θ T) (a T) * TMA.Dsc T : ℝ) : ℂ)‖ ≤ ε * TMA.Dsc T := by
  have _ := hP
  intro ε hε
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (P.continuous.continuousOn (s := Set.Icc 0 1))
  set c : ℝ := 1 / (1 + |B|) with hcdef
  have hc0 : 0 < c := by positivity
  set P' := Polynomial.C c * P
  have hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P'.eval x| ≤ 1 := by
    intro x hx
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos hc0]
    have h1 : |P.eval x| ≤ |B| := (Real.norm_eq_abs _ ▸ hB x hx).trans (le_abs_self B)
    rw [hcdef, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  filter_upwards [Asm.mixed_core hRH w P' hPb hθ hθ' hh hh' R M a ha (c * ε) (by positivity)]
    with T ⟨v, hv, hb⟩
  refine ⟨v / c, ?_, ?_⟩
  · have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have hfun : (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (detector P θ T z * star (Xpoly (a T) z))) = fun z : Zeta23.zetaZeroConfig.carrier =>
          (TMA.cw w.h T z : ℂ) * (detector P' θ T z * star (Xpoly (a T) z)) / (c : ℂ) := by
      funext z
      unfold detector
      rw [Asm.Bmol_smul]
      field_simp
    rw [hfun]
    exact hv.div_const (c : ℂ)
  · rw [Asm.MM_smul] at hb
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have e : v / c - ((w.kap1 * MM T (molCoef P θ T) (a T) * TMA.Dsc T : ℝ) : ℂ) =
        (v - ((w.kap1 * (c * MM T (molCoef P θ T) (a T)) * TMA.Dsc T : ℝ) : ℂ)) / c := by
      push_cast
      field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, div_le_iff₀ hc0]
    linarith

end Distinct67.WPD
end
end Src_Distinct67_WPD_Asm_Main

section Src_Distinct67_WPD_MM_Comb

open Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.MMAux

open Distinct67 Distinct67.WPB.MB

theorem mem_dpt_append {d r : ℕ} {Y : ℝ} {p : Fin d → ℕ} {q : Fin r → ℕ} :
    Fin.append p q ∈ distinctPrimeTuples (d + r) Y ↔
      p ∈ distinctPrimeTuples d Y ∧ q ∈ distinctPrimeTuples r Y ∧ ∀ i j, p i ≠ q j := by
  simp only [mem_dpt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => by simpa using h1 (Fin.castAdd r i), fun a b hab => ?_⟩,
      ⟨fun j => by simpa using h1 (Fin.natAdd d j), fun a b hab => ?_⟩, fun i j hij => ?_⟩
    · have := @h2 (Fin.castAdd r a) (Fin.castAdd r b) (by simpa using hab)
      exact Fin.castAdd_injective _ _ this
    · have := @h2 (Fin.natAdd d a) (Fin.natAdd d b) (by simpa using hab)
      exact Fin.natAdd_injective _ _ this
    · have := @h2 (Fin.castAdd r i) (Fin.natAdd d j) (by simpa using hij)
      have h3 := congrArg Fin.val this
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h3
      have := i.isLt
      omega
  · rintro ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩, hpq⟩
    refine ⟨fun k => ?_, fun a b hab => ?_⟩
    · induction k using Fin.addCases with
      | left i => simpa using hp1 i
      | right j => simpa using hq1 j
    · induction a using Fin.addCases with
      | left i =>
        induction b using Fin.addCases with
        | left i' =>
          simp only [Fin.append_left] at hab
          rw [hp2 hab]
        | right j' =>
          simp only [Fin.append_left, Fin.append_right] at hab
          exact absurd hab (hpq i j')
      | right j =>
        induction b using Fin.addCases with
        | left i' =>
          simp only [Fin.append_left, Fin.append_right] at hab
          exact absurd hab.symm (hpq i' j)
        | right j' =>
          simp only [Fin.append_right] at hab
          rw [hq2 hab]

theorem sum_dpt_append (d r : ℕ) (Y : ℝ) (F : (Fin (d + r) → ℕ) → ℝ) :
    ∑ w ∈ distinctPrimeTuples (d + r) Y, F w =
      ∑ p ∈ distinctPrimeTuples d Y, ∑ q ∈ (distinctPrimeTuples r Y).filter (fun q => ∀ i j, p i ≠ q j),
        F (Fin.append p q) := by
  classical
  have e : ∑ x ∈ (distinctPrimeTuples d Y ×ˢ distinctPrimeTuples r Y).filter (fun x => ∀ i j, x.1 i ≠ x.2 j),
      F (Fin.append x.1 x.2) =
      ∑ p ∈ distinctPrimeTuples d Y, ∑ q ∈ (distinctPrimeTuples r Y).filter (fun q => ∀ i j, p i ≠ q j),
        F (Fin.append p q) := by
    rw [Finset.sum_filter,
      Finset.sum_product' (f := fun p q => if ∀ i j, p i ≠ q j then F (Fin.append p q) else 0)]
    simp_rw [Finset.sum_filter]
  rw [← e]
  refine Finset.sum_nbij' (fun w => (fun i => w (Fin.castAdd r i), fun j => w (Fin.natAdd d j)))
    (fun x => Fin.append x.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    have hw' : Fin.append (fun i => w (Fin.castAdd r i)) (fun j => w (Fin.natAdd d j)) ∈
        distinctPrimeTuples (d + r) Y := by
      rw [Fin.append_castAdd_natAdd]; exact hw
    obtain ⟨h1, h2, h3⟩ := mem_dpt_append.mp hw'
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨h1, h2⟩, h3⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    exact mem_dpt_append.mpr ⟨hx.1.1, hx.1.2, hx.2⟩
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro x _
    refine Prod.ext ?_ ?_
    · funext i; exact Fin.append_left _ _ i
    · funext j; exact Fin.append_right _ _ j
  · intro w _
    simp only [Fin.append_castAdd_natAdd]

def Sk {d : ℕ} (p : Fin d → ℕ) (k : ℕ) : Finset (Fin d) := Finset.univ.filter (fun i => p i ∣ k)

theorem prod_eq_prod_image' {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (A : Finset (Fin d)) :
    ∏ i ∈ A, p i = ∏ a ∈ A.image p, a := by
  classical
  exact (Finset.prod_image (f := fun a => a) (fun a _ b _ h => hp h)).symm

theorem prod_Sk_dvd {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) (k : ℕ) :
    ∏ i ∈ Sk p k, p i ∣ k := by
  classical
  rw [prod_eq_prod_image' hp]
  refine Finset.prod_primes_dvd k (fun a ha => ?_) (fun a ha => ?_)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact (hpr i).prime
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hi).2

theorem coprime_div_Sk {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) {k : ℕ}
    (hk : Squarefree k) : Nat.Coprime (k / ∏ i ∈ Sk p k, p i) (∏ i, p i) := by
  refine Nat.Coprime.prod_right fun i _ => ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hpr i)]
  intro h
  have hg := prod_Sk_dvd hp hpr k
  have hdk : p i ∣ k := h.trans (Nat.div_dvd_of_dvd hg)
  have hi : i ∈ Sk p k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdk⟩
  have h1 : p i ∣ ∏ j ∈ Sk p k, p j := Finset.dvd_prod_of_mem p hi
  have h2 : p i * p i ∣ k := by
    have := Nat.mul_dvd_mul h1 h
    rwa [Nat.mul_div_cancel' hg] at this
  exact (hpr i).one_lt.ne' (Nat.isUnit_iff.mp (hk _ h2))

theorem Sk_mul {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (S : Finset (Fin d)) {k' : ℕ} (hk' : Nat.Coprime k' (∏ i, p i)) : Sk p ((∏ i ∈ S, p i) * k') = S := by
  ext i
  simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases (Nat.Prime.dvd_mul (hpr i)).mp h with h1 | h1
    · exact (WPB.WK.dvd_prod_iff p hp hpr S i).mp h1
    · exfalso
      have h2 : p i ∣ ∏ j, p j := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
      have h3 : Nat.Coprime (p i) (∏ j, p j) := Nat.Coprime.coprime_dvd_left h1 hk'
      exact ((Nat.Prime.coprime_iff_not_dvd (hpr i)).mp h3) h2
  · intro h
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem p h) _

theorem sum_gcd_split {d : ℕ} (p : Fin d → ℕ) (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) (N : ℕ)
    (f : ℕ → ℝ) (hf : ∀ k, f k ≠ 0 → 1 ≤ k ∧ k ≤ N ∧ Squarefree k) :
    ∑ k ∈ Finset.Icc 1 N, f k =
      ∑ S : Finset (Fin d), ∑ k' ∈ (Finset.Icc 1 N).filter (fun k' => Nat.Coprime k' (∏ i, p i)),
        f ((∏ i ∈ S, p i) * k') := by
  classical
  rw [← Finset.sum_product' (f := fun S k' => f ((∏ i ∈ S, p i) * k'))]
  refine Finset.sum_bij_ne_zero (fun k _ _ => (Sk p k, k / ∏ i ∈ Sk p k, p i)) ?_ ?_ ?_ ?_
  · intro k _ hfk
    obtain ⟨h1, h2, h3⟩ := hf k hfk
    have hg := prod_Sk_dvd hp hpr k
    have hgpos : 0 < ∏ i ∈ Sk p k, p i := Finset.prod_pos fun i _ => (hpr i).pos
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg) hgpos, (Nat.div_le_self _ _).trans h2⟩,
      coprime_div_Sk hp hpr h3⟩
  · intro k₁ _ _ k₂ _ _ he
    simp only [Prod.mk.injEq] at he
    calc k₁ = (∏ i ∈ Sk p k₁, p i) * (k₁ / ∏ i ∈ Sk p k₁, p i) :=
          (Nat.mul_div_cancel' (prod_Sk_dvd hp hpr k₁)).symm
      _ = (∏ i ∈ Sk p k₂, p i) * (k₂ / ∏ i ∈ Sk p k₂, p i) := by rw [he.2, he.1]
      _ = k₂ := Nat.mul_div_cancel' (prod_Sk_dvd hp hpr k₂)
  · rintro ⟨S, k'⟩ hx hne
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hx
    obtain ⟨h1, h2, -⟩ := hf _ hne
    refine ⟨(∏ i ∈ S, p i) * k', Finset.mem_Icc.mpr ⟨h1, h2⟩, hne, ?_⟩
    have hS := Sk_mul hp hpr S hx.2
    simp only [hS, Prod.mk.injEq, true_and]
    exact Nat.mul_div_cancel_left k' (Finset.prod_pos fun i _ => (hpr i).pos)
  · intro k _ _
    simp only
    rw [Nat.mul_div_cancel' (prod_Sk_dvd hp hpr k)]

theorem coprime_tuple_iff {d r : ℕ} {p : Fin d → ℕ} (hpr : ∀ i, (p i).Prime) {q : Fin r → ℕ}
    (hqr : ∀ j, (q j).Prime) : Nat.Coprime (∏ j, q j) (∏ i, p i) ↔ ∀ i j, p i ≠ q j := by
  constructor
  · intro h i j hij
    have := Nat.coprime_prod_right_iff.mp (Nat.coprime_prod_left_iff.mp h j (Finset.mem_univ _)) i
      (Finset.mem_univ _)
    rw [Nat.coprime_primes (hqr j) (hpr i)] at this
    exact this hij.symm
  · intro h
    refine Nat.Coprime.prod_left fun j _ => Nat.Coprime.prod_right fun i _ => ?_
    rw [Nat.coprime_primes (hqr j) (hpr i)]
    exact fun hij => h i j hij.symm

theorem sum_coprime_split {d : ℕ} {p : Fin d → ℕ} (hpr : ∀ i, (p i).Prime) (N : ℕ) (Y : ℝ) (hNY : N ≤ ⌊Y⌋₊)
    (f : ℕ → ℝ)
    (hf : ∀ k, Nat.Coprime k (∏ i, p i) → f k ≠ 0 → k ≤ N ∧ Squarefree k ∧ k.primeFactors.card < 3) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.Coprime k (∏ i, p i)), f k =
      ∑ r ∈ Finset.range 3, ((r.factorial : ℝ))⁻¹ *
        ∑ q ∈ (distinctPrimeTuples r Y).filter (fun q => ∀ i j, p i ≠ q j), f (∏ j, q j) := by
  classical
  set F : ℕ → ℝ := fun k => if Nat.Coprime k (∏ i, p i) then f k else 0 with hF
  have hFf : ∀ k, F k ≠ 0 → Nat.Coprime k (∏ i, p i) ∧ f k ≠ 0 := by
    intro k hk
    by_cases hc : Nat.Coprime k (∏ i, p i)
    · refine ⟨hc, fun h => hk ?_⟩
      simp only [hF, h, ite_self]
    · exact absurd (by simp only [hF, hc, if_false]) hk
  rw [Finset.sum_filter]
  show ∑ k ∈ Finset.Icc 1 N, F k = _
  rw [sum_split_card (Finset.Icc 1 N) F 3 (fun k _ hk => (hf k (hFf k hk).1 (hFf k hk).2).2.2)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e1 : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.primeFactors.card = r), F k =
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Squarefree k ∧ k.primeFactors.card = r), F k := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : F k = 0
    · simp [hk]
    · have hsq := (hf k (hFf k hk).1 (hFf k hk).2).2.1
      simp [hsq]
  have e2 := sum_dpt_prod r N Y hNY F (fun q _ hne => (hf _ (hFf _ hne).1 (hFf _ hne).2).1)
  have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
  rw [e1, eq_inv_mul_iff_mul_eq₀ hfac, ← e2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqr : ∀ j, (q j).Prime := fun j => ((mem_dpt.mp hq).1 j).2
  by_cases h : ∀ i j, p i ≠ q j
  · rw [if_pos h]
    simp only [hF, if_pos ((coprime_tuple_iff hpr hqr).mpr h)]
  · rw [if_neg h]
    simp only [hF]
    rw [if_neg (fun hc => h ((coprime_tuple_iff hpr hqr).mp hc))]

theorem sort_image_getD {d : ℕ} {p : Fin d → ℕ} (hp : StrictMono p) (i : Fin d) :
    ((Finset.univ.image p).sort (· ≤ ·)).getD i 0 = p i := by
  classical
  have hc : (Finset.univ.image p).card = d := by
    rw [Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_fin]
  have h := Finset.orderEmbOfFin_unique hc (f := p) (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) hp
  have hlen : (i : ℕ) < ((Finset.univ.image p).sort (· ≤ ·)).length := by
    rw [Finset.length_sort, hc]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hlen, congrFun h i, Finset.orderEmbOfFin_apply]
  rfl

theorem kernCoef_tuple {d : ℕ} (K : (Fin d → ℝ) → ℝ) (hKs : FnSymm K) (T : ℝ) {p : Fin d → ℕ}
    (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) :
    kernCoef d K T (∏ i, p i) = (∏ i, un T (p i)) * K (fun i => un T (p i)) := by
  classical
  rw [kernCoef, if_pos ⟨squarefree_prod_tuple hp hpr, card_primeFactors_prod_tuple hp hpr⟩,
    primeFactors_prod_tuple hp hpr, Finset.prod_image (fun a _ b _ h => hp h)]
  congr 1
  set σ := Tuple.sort p
  have hmono : StrictMono (p ∘ σ) := (Tuple.monotone_sort p).strictMono_of_injective (hp.comp σ.injective)
  have himg : Finset.univ.image p = Finset.univ.image (p ∘ σ) := by
    rw [← Finset.image_image, Finset.image_univ_of_surjective σ.surjective]
  rw [himg]
  simp_rw [sort_image_getD hmono]
  exact hKs σ (fun i => un T (p i))

theorem squarefree_prod_sub {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (A : Finset (Fin d)) : Squarefree (∏ i ∈ A, p i) :=
  (squarefree_prod_tuple hp hpr).squarefree_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ A))

theorem varpi_prod {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (A : Finset (Fin d)) : varpi (∏ i ∈ A, p i) = ∑ i ∈ A, Real.log (p i) ^ 2 := by
  classical
  have hpr' : ∀ a ∈ A.image p, a.Prime := fun a ha => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha; exact hpr i
  have hsq := squarefree_prod_sub hp hpr A
  rw [varpi, ← Finset.sum_filter_of_ne (p := Nat.Prime) ?_]
  · rw [← Nat.primeFactors_eq_to_filter_divisors_prime, prod_eq_prod_image' hp, Nat.primeFactors_prod hpr',
      Finset.sum_image (fun a _ b _ h => hp h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (hpr i), sq]
  · intro e he hne
    have hΛ : ArithmeticFunction.vonMangoldt e ≠ 0 := left_ne_zero_of_mul hne
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hΛ
    exact Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors he), hΛ⟩

theorem moebius_prod_tuple {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (A : Finset (Fin d)) : (ArithmeticFunction.moebius (∏ i ∈ A, p i) : ℝ) = (-1) ^ A.card := by
  have h : ArithmeticFunction.moebius (∏ i ∈ A, p i) = ∏ i ∈ A, ArithmeticFunction.moebius (p i) :=
    ArithmeticFunction.isMultiplicative_moebius.map_prod p A fun i _ j _ hij =>
      (Nat.coprime_primes (hpr i) (hpr j)).mpr (hp.ne hij)
  rw [h, Finset.prod_congr rfl fun i _ => ArithmeticFunction.moebius_apply_prime (hpr i), Finset.prod_const]
  push_cast
  ring

def cexp (T : ℝ) (k' n' : ℕ) : ℝ :=
  if k' = 1 then (Real.log T - Real.log n') ^ 2 / 2 - varpi n'
  else if k'.Prime then Real.log k' / ((k' : ℝ) - 1) * (Real.log n' - Real.log T + Real.log k' / 2)
  else if Squarefree k' ∧ k'.primeFactors.card = 2 then
    ∏ l ∈ k'.primeFactors, Real.log l / ((l : ℝ) - 1)
  else 0

theorem ckn_eq (T : ℝ) (k n : ℕ) : ckn T k n = cexp T (k / Nat.gcd k n) (n / Nat.gcd k n) := rfl

theorem ckn_mul (T : ℝ) {g k' m : ℕ} (hg : 0 < g) (hcop : Nat.Coprime k' m) :
    ckn T (g * k') (g * m) = cexp T k' m := by
  rw [ckn_eq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one, Nat.mul_div_cancel_left _ hg,
    Nat.mul_div_cancel_left _ hg]

theorem cexp_support {T : ℝ} {k' m : ℕ} (h : cexp T k' m ≠ 0) :
    Squarefree k' ∧ k'.primeFactors.card < 3 := by
  unfold cexp at h
  split_ifs at h with h1 h2 h3
  · subst h1; simp
  · refine ⟨h2.prime.squarefree, ?_⟩
    rw [h2.primeFactors]; simp
  · exact ⟨h3.1, by omega⟩
  · exact absurd rfl h

end Distinct67.WPD.MMAux
end
end Src_Distinct67_WPD_MM_Comb

section Src_Distinct67_WPD_MM_Ident

open Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.MMAux

open Distinct67 Distinct67.WPB.MB

def lam (q : ℕ) : ℝ := Real.log q / q

def c2 (q : ℕ) : ℝ := Real.log q / ((q : ℝ) - 1)

def eps (q : ℕ) : ℝ := Real.log q / ((q : ℝ) * ((q : ℝ) - 1))

def dl (d : ℕ) {e : ℕ} (i : Fin e) (q : ℕ) : ℝ := if d ≤ (i : ℕ) then eps q else 0

def Pc (P : Polynomial ℝ) (θ t : ℝ) : ℝ := P.eval (1 - min (max t 0) θ / θ)

def ind (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0

def psi (r : ℕ) {d : ℕ} (S : Finset (Fin d)) (u : Fin d → ℝ) (s : ℝ) : ℝ :=
  match r with
  | 0 => (1 - ∑ i ∈ Sᶜ, u i) ^ 2 / 2 - ∑ i ∈ Sᶜ, u i ^ 2
  | 1 => 1 - ∑ i ∈ Sᶜ, u i - s / 2
  | _ => 1

def Hr (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) {d : ℕ} (u : Fin d → ℝ) (s : ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * (Pc P θ (∑ i ∈ S, u i + s) * psi r S u s)

def Gr (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (K : (Fin d → ℝ) → ℝ) (r : ℕ) (x : Fin (d + r) → ℝ) : ℝ :=
  K (fun i => x (Fin.castAdd r i)) * (∏ j : Fin r, ind (x (Fin.natAdd d j))) *
    Hr P θ r (fun i => x (Fin.castAdd r i)) (∑ j : Fin r, x (Fin.natAdd d j))

theorem Pc_eq {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : 0 ≤ t) :
    Ptilde P θ t = Pc P θ t := by
  rw [Ptilde_eqOn hP hθ (Set.mem_Ici.mpr ht), Pc, max_eq_left ht]

theorem lam_add_eps {q : ℕ} (hq : 2 ≤ q) : lam q + eps q = c2 q := by
  have h1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (q : ℝ) ≠ 0 := by linarith
  simp only [lam, eps, c2]
  field_simp
  ring

theorem un_nonneg {T : ℝ} (hT : 1 < T) {q : ℕ} (hq : 1 ≤ q) : 0 ≤ un T q :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hq)) (Real.log_pos hT).le

theorem un_prod {T : ℝ} {ι : Type*} (A : Finset ι) {f : ι → ℕ} (hf : ∀ i ∈ A, f i ≠ 0) :
    un T (∏ i ∈ A, f i) = ∑ i ∈ A, un T (f i) := by
  simp only [un]
  rw [← Finset.sum_div, Nat.cast_prod, Real.log_prod (fun i hi => by exact_mod_cast hf i hi)]

theorem un_mul {T : ℝ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : un T (a * b) = un T a + un T b := by
  simp only [un]
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb), add_div]

theorem le_floor_of_un_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) {R' R : ℝ} (hk' : un T k ≤ R')
    (hR : R' ≤ R) : k ≤ ⌊T ^ R⌋₊ := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : Real.log k ≤ Real.log T * R' := by
    rw [un, div_le_iff₀ hL] at hk'; linarith
  apply Nat.le_floor
  calc (k : ℝ) = Real.exp (Real.log k) := (Real.exp_log hk0).symm
    _ ≤ Real.exp (Real.log T * R') := Real.exp_le_exp.mpr h1
    _ = T ^ R' := (Real.rpow_def_of_pos (by linarith) R').symm
    _ ≤ T ^ R := Real.rpow_le_rpow_of_exponent_le hT.le hR

theorem molCoef_supp {P : Polynomial ℝ} {θ T R : ℝ} (hT : 1 < T) (hθR : θ ≤ R) {k : ℕ}
    (hk : molCoef P θ T k ≠ 0) : 1 ≤ k ∧ k ≤ ⌊T ^ R⌋₊ ∧ Squarefree k := by
  have hμ : ArithmeticFunction.moebius k ≠ 0 := by
    intro h; apply hk; simp [molCoef, h]
  have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
  have hPt : Ptilde P θ (un T k) ≠ 0 := right_ne_zero_of_mul hk
  have hu : un T k ≤ θ := by
    by_contra h
    apply hPt
    simp only [Ptilde]
    rw [if_neg (fun h' => h h'.2)]
  exact ⟨hk1, le_floor_of_un_le hT hk1 hu hθR, hsq⟩

theorem cexp_eval {T : ℝ} (hT : 1 < T) {d r : ℕ} (hr : r < 3) {p : Fin d → ℕ} (hp : Function.Injective p)
    (hpr : ∀ i, (p i).Prime) {q : Fin r → ℕ} (hq : Function.Injective q) (hqr : ∀ j, (q j).Prime)
    (S : Finset (Fin d)) :
    (-1 : ℝ) ^ r * cexp T (∏ j, q j) (∏ i ∈ Sᶜ, p i) * (Real.log T)⁻¹ ^ 2 =
      (Real.log T)⁻¹ ^ r * (∏ j, c2 (q j)) * psi r S (fun i => un T (p i)) (∑ j, un T (q j)) := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hLne : Real.log T ≠ 0 := hL.ne'
  have hlogm : Real.log ((∏ i ∈ Sᶜ, p i : ℕ) : ℝ) = Real.log T * ∑ i ∈ Sᶜ, un T (p i) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hpr i).ne_zero), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [un]; field_simp
  have hvarpi : varpi (∏ i ∈ Sᶜ, p i) = Real.log T ^ 2 * ∑ i ∈ Sᶜ, un T (p i) ^ 2 := by
    rw [varpi_prod hp hpr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [un]; field_simp
  interval_cases r
  · simp only [Fin.prod_univ_zero, cexp, ↓reduceIte, psi, pow_zero, one_mul]
    rw [hlogm, hvarpi]
    field_simp
  · rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.sum_univ_one]
    have h0 := hqr 0
    rw [cexp, if_neg h0.one_lt.ne', if_pos h0, hlogm]
    rw [show Real.log (q 0 : ℝ) / ((q 0 : ℝ) - 1) = c2 (q 0) from rfl]
    simp only [psi, un]
    field_simp
    ring
  · have hc := card_primeFactors_prod_tuple hq hqr
    have hsq := squarefree_prod_tuple hq hqr
    have hne1 : ∏ j, q j ≠ 1 := fun h => by rw [h] at hc; simp at hc
    have hnp : ¬ (∏ j, q j).Prime := fun h => by rw [h.primeFactors] at hc; simp at hc
    rw [cexp, if_neg hne1, if_neg hnp, if_pos ⟨hsq, hc⟩, primeFactors_prod_tuple hq hqr,
      Finset.prod_image (fun a _ b _ h => hq h)]
    simp only [psi, c2]
    ring

theorem term_eval {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {T : ℝ} (hT : 1 < T) {r : ℕ} (hr : r < 3)
    {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    {q : Fin r → ℕ} (hq : Function.Injective q) (hqr : ∀ j, (q j).Prime) (hpq : ∀ i j, p i ≠ q j)
    (S : Finset (Fin d)) :
    kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
      ((Real.log T)⁻¹ ^ 2 * (molCoef P θ T ((∏ i ∈ S, p i) * ∏ j, q j) *
        ckn T ((∏ i ∈ S, p i) * ∏ j, q j) (∏ i, p i))) =
    (Real.log T)⁻¹ ^ (d + r) * ((∏ i, lam (p i)) * ∏ j, c2 (q j)) *
      (K (fun i => un T (p i)) * ((-1 : ℝ) ^ S.card *
        (Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
          psi r S (fun i => un T (p i)) (∑ j, un T (q j))))) := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hP0 : ∏ i, (p i : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hpr i).ne_zero
  have h1 : kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) =
      (Real.log T)⁻¹ ^ d * (∏ i, lam (p i)) * K (fun i => un T (p i)) := by
    rw [kernCoef_tuple K hKs T hp hpr, prod_un_eq, Nat.cast_prod]
    simp only [lam, Finset.prod_div_distrib]
    field_simp
  have hqp : Nat.Coprime (∏ j, q j) (∏ i, p i) := (coprime_tuple_iff hpr hqr).mpr hpq
  have hcopS : Nat.Coprime (∏ i ∈ S, p i) (∏ j, q j) :=
    (hqp.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ S))).symm
  have hS0 : ∀ i ∈ S, p i ≠ 0 := fun i _ => (hpr i).ne_zero
  have hq0 : ∀ j ∈ (Finset.univ : Finset (Fin r)), q j ≠ 0 := fun j _ => (hqr j).ne_zero
  have hun : un T ((∏ i ∈ S, p i) * ∏ j, q j) = ∑ i ∈ S, un T (p i) + ∑ j, un T (q j) := by
    rw [un_mul (Finset.prod_ne_zero_iff.mpr hS0) (Finset.prod_ne_zero_iff.mpr hq0), un_prod S hS0,
      un_prod Finset.univ hq0]
  have hnn : 0 ≤ ∑ i ∈ S, un T (p i) + ∑ j, un T (q j) :=
    add_nonneg (Finset.sum_nonneg fun i _ => un_nonneg hT (hpr i).one_lt.le)
      (Finset.sum_nonneg fun j _ => un_nonneg hT (hqr j).one_lt.le)
  have h2 : molCoef P θ T ((∏ i ∈ S, p i) * ∏ j, q j) =
      (-1) ^ S.card * (-1) ^ r * Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) := by
    rw [molCoef, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcopS, hun,
      Pc_eq hP hθ hnn]
    push_cast
    rw [moebius_prod_tuple hp hpr S]
    have := moebius_prod_tuple hq hqr Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [this]
  have hcop' : Nat.Coprime (∏ j, q j) (∏ i ∈ Sᶜ, p i) :=
    hqp.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ Sᶜ))
  have h3 : ckn T ((∏ i ∈ S, p i) * ∏ j, q j) (∏ i, p i) = cexp T (∏ j, q j) (∏ i ∈ Sᶜ, p i) := by
    rw [← Finset.prod_mul_prod_compl S p]
    exact ckn_mul T (Finset.prod_pos fun i _ => (hpr i).pos) hcop'
  have h4 := cexp_eval hT hr hp hpr hq hqr S
  rw [h1, h2, h3]
  calc (Real.log T)⁻¹ ^ d * (∏ i, lam (p i)) * K (fun i => un T (p i)) *
        ((Real.log T)⁻¹ ^ 2 * ((-1) ^ S.card * (-1) ^ r * Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
          cexp T (∏ j, q j) (∏ i ∈ Sᶜ, p i)))
      = (Real.log T)⁻¹ ^ d * (∏ i, lam (p i)) * K (fun i => un T (p i)) *
        ((-1) ^ S.card * Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
          ((-1 : ℝ) ^ r * cexp T (∏ j, q j) (∏ i ∈ Sᶜ, p i) * (Real.log T)⁻¹ ^ 2)) := by ring
    _ = _ := by rw [h4, pow_add]; ring

theorem Gr_append {P : Polynomial ℝ} {θ : ℝ} {d : ℕ} (K : (Fin d → ℝ) → ℝ) {r : ℕ} {T : ℝ} (hT : 1 < T)
    (p : Fin d → ℕ) {q : Fin r → ℕ} (hqr : ∀ j, (q j).Prime) :
    Gr P θ K r (fun i => un T (Fin.append p q i)) =
      K (fun i => un T (p i)) * Hr P θ r (fun i => un T (p i)) (∑ j, un T (q j)) := by
  simp only [Gr, Fin.append_left, Fin.append_right]
  rw [Finset.prod_eq_one (fun j _ => by rw [ind, if_pos (un_nonneg hT (hqr j).one_lt.le)]), mul_one]

theorem weight_append {d r : ℕ} (p : Fin d → ℕ) {q : Fin r → ℕ} (hqr : ∀ j, (q j).Prime) :
    ∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i)) = (∏ i, lam (p i)) * ∏ j, c2 (q j) := by
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.append_left, dl, if_neg (by simp), add_zero]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.append_right, dl, if_pos (by simp), lam_add_eps (hqr j).two_le]

theorem inner_eq {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {R : ℝ} (hθR : θ ≤ R) {T : ℝ} (hT : 1 < T)
    {p : Fin d → ℕ} (hpd : p ∈ distinctPrimeTuples d (T ^ R)) :
    kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
      ∑ k ∈ Finset.Icc 1 ⌊T ^ R⌋₊, (Real.log T)⁻¹ ^ 2 * (molCoef P θ T k * ckn T k (∏ i, p i)) =
    ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
      ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
        (Real.log T)⁻¹ ^ (d + r) * ((∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i))) *
          Gr P θ K r (fun i => un T (Fin.append p q i))) := by
  classical
  have hp : Function.Injective p := (mem_dpt.mp hpd).2
  have hpr : ∀ i, (p i).Prime := fun i => ((mem_dpt.mp hpd).1 i).2
  set N := ⌊T ^ R⌋₊ with hN
  set f : ℕ → ℝ := fun k => (Real.log T)⁻¹ ^ 2 * (molCoef P θ T k * ckn T k (∏ i, p i)) with hfdef
  have hfmol : ∀ k, f k ≠ 0 → molCoef P θ T k ≠ 0 := fun k hk h => hk (by simp [hfdef, h])
  have hf : ∀ k, f k ≠ 0 → 1 ≤ k ∧ k ≤ N ∧ Squarefree k := fun k hk => molCoef_supp hT hθR (hfmol k hk)
  have hfS : ∀ S : Finset (Fin d), ∀ k', Nat.Coprime k' (∏ i, p i) → f ((∏ i ∈ S, p i) * k') ≠ 0 →
      k' ≤ N ∧ Squarefree k' ∧ k'.primeFactors.card < 3 := by
    intro S k' hk' hne
    obtain ⟨h1, h2, h3⟩ := hf _ hne
    have hg : 0 < ∏ i ∈ S, p i := Finset.prod_pos fun i _ => (hpr i).pos
    have hc : ckn T ((∏ i ∈ S, p i) * k') (∏ i, p i) ≠ 0 := fun h => hne (by simp [hfdef, h])
    rw [← Finset.prod_mul_prod_compl S p,
      ckn_mul T hg (hk'.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ Sᶜ)))]
      at hc
    exact ⟨(Nat.le_mul_of_pos_left k' hg).trans h2, h3.squarefree_of_dvd (Dvd.intro_left _ rfl),
      (cexp_support hc).2⟩
  have key : ∀ r ∈ Finset.range 3, ∀ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
      ∑ S : Finset (Fin d), kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * f ((∏ i ∈ S, p i) * ∏ j, q j) =
        (Real.log T)⁻¹ ^ (d + r) * ((∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i))) *
          Gr P θ K r (fun i => un T (Fin.append p q i))) := by
    intro r hr q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    have hqi : Function.Injective q := (mem_dpt.mp hq1).2
    have hqr : ∀ j, (q j).Prime := fun j => ((mem_dpt.mp hq1).1 j).2
    have hr3 : r < 3 := Finset.mem_range.mp hr
    simp only [hfdef]
    rw [Finset.sum_congr rfl fun S _ => term_eval hP hθ hKs hT hr3 hp hpr hqi hqr hq2 S,
      ← Finset.mul_sum, Gr_append K hT p hqr, weight_append p hqr]
    simp only [← Finset.mul_sum, Hr]
    ring
  calc kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 N, f k
      = kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * ∑ S : Finset (Fin d),
          ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
            ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
              f ((∏ i ∈ S, p i) * ∏ j, q j) := by
        rw [sum_gcd_split p hp hpr N f hf]
        congr 1
        exact Finset.sum_congr rfl fun S _ =>
          sum_coprime_split hpr N (T ^ R) le_rfl (fun k' => f ((∏ i ∈ S, p i) * k')) (hfS S)
    _ = ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
          ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
            ∑ S : Finset (Fin d), kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
              f ((∏ i ∈ S, p i) * ∏ j, q j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun S _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun r hr => ?_
        congr 1
        exact Finset.sum_congr rfl fun q hq => key r hr q hq

theorem kernCoef_supp {d : ℕ} {K : (Fin d → ℝ) → ℝ} {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, u i ≤ R₀)
    (hdR : (d : ℝ) * R₀ ≤ R) {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : kernCoef d K T n ≠ 0) :
    (1 ≤ n ∧ n ≤ ⌊T ^ R⌋₊) ∧ Squarefree n ∧ n.primeFactors.card = d := by
  unfold kernCoef at hn
  split_ifs at hn with hc
  · refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hc.1.ne_zero, ?_⟩, hc⟩
    have hK := right_ne_zero_of_mul hn
    have hpf : ∀ ℓ ∈ n.primeFactors, (ℓ : ℝ) ≤ T ^ R₀ := by
      intro ℓ hℓ
      have hmem : ℓ ∈ n.primeFactors.sort (· ≤ ·) := (Finset.mem_sort _).mpr hℓ
      obtain ⟨i, hi, hiℓ⟩ := List.getElem_of_mem hmem
      have hlen : (n.primeFactors.sort (· ≤ ·)).length = d := by rw [Finset.length_sort, hc.2]
      have hid : i < d := hlen ▸ hi
      have h1 := hR₀ _ hK ⟨i, hid⟩
      simp only [List.getD_eq_getElem _ _ hi, hiℓ] at h1
      have hℓ1 : 1 ≤ ℓ := (Nat.prime_of_mem_primeFactors hℓ).one_lt.le
      have hL : 0 < Real.log T := Real.log_pos hT
      have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
      have h2 : Real.log ℓ ≤ Real.log T * R₀ := by rw [un, div_le_iff₀ hL] at h1; linarith
      calc (ℓ : ℝ) = Real.exp (Real.log ℓ) := (Real.exp_log hℓ0).symm
        _ ≤ Real.exp (Real.log T * R₀) := Real.exp_le_exp.mpr h2
        _ = T ^ R₀ := (Real.rpow_def_of_pos (by linarith) R₀).symm
    apply Nat.le_floor
    have hT0 : 0 ≤ T ^ R₀ := Real.rpow_nonneg (by linarith) R₀
    calc (n : ℝ) = ∏ ℓ ∈ n.primeFactors, (ℓ : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hc.1]
      _ ≤ ∏ _ℓ ∈ n.primeFactors, T ^ R₀ :=
          Finset.prod_le_prod (fun ℓ _ => Nat.cast_nonneg ℓ) hpf
      _ = T ^ ((d : ℝ) * R₀) := by
          rw [Finset.prod_const, hc.2, mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ T ^ R := Real.rpow_le_rpow_of_exponent_le hT.le hdR
  · exact absurd rfl hn

theorem MM_eq {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, u i ≤ R₀)
    (hθR : θ ≤ R) (hdR : (d : ℝ) * R₀ ≤ R) {T : ℝ} (hT : 1 < T) :
    MM T (molCoef P θ T) (kernCoef d K T) =
      (d.factorial : ℝ)⁻¹ * ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
        ((Real.log T)⁻¹ ^ (d + r) * ∑ w ∈ distinctPrimeTuples (d + r) (T ^ R),
          (∏ i, (lam (w i) + dl d i (w i))) * Gr P θ K r (fun i => un T (w i))) := by
  classical
  set N := ⌊T ^ R⌋₊ with hN
  set x := molCoef P θ T
  set a := kernCoef d K T
  have hxs : ∀ k, x k ≠ 0 → k ∈ Finset.Icc 1 N := fun k hk => by
    obtain ⟨h1, h2, -⟩ := molCoef_supp hT hθR hk
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have has : ∀ n, a n ≠ 0 → (1 ≤ n ∧ n ≤ N) ∧ Squarefree n ∧ n.primeFactors.card = d :=
    fun n hn => kernCoef_supp hR₀ hdR hT hn

  have h1 : MM T x a = ∑ n ∈ Finset.Icc 1 N, a n / n *
      ∑ k ∈ Finset.Icc 1 N, (Real.log T)⁻¹ ^ 2 * (x k * ckn T k n) := by
    have hin : ∀ k, ∑' n : ℕ, x k * a n / n * ckn T k n =
        ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n := by
      intro k
      refine tsum_eq_sum fun n hn => ?_
      have : a n = 0 := by
        by_contra h
        exact hn (Finset.mem_Icc.mpr (has n h).1)
      simp [this]
    have hout : ∑' k : ℕ, ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n =
        ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n := by
      refine tsum_eq_sum fun k hk => ?_
      have : x k = 0 := by
        by_contra h
        exact hk (hxs k h)
      simp [this]
    rw [MM]
    simp_rw [hin]
    rw [hout]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring

  set Φ : ℕ → ℝ := fun n => a n / n * ∑ k ∈ Finset.Icc 1 N, (Real.log T)⁻¹ ^ 2 * (x k * ckn T k n) with hΦ
  have hΦa : ∀ n, Φ n ≠ 0 → a n ≠ 0 := fun n hn h => hn (by simp [hΦ, h])
  have h2 : ∑ n ∈ Finset.Icc 1 N, Φ n =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Squarefree n ∧ n.primeFactors.card = d), Φ n :=
    (Finset.sum_filter_of_ne fun n _ hn => (has n (hΦa n hn)).2).symm
  have h3 := sum_dpt_prod d N (T ^ R) le_rfl Φ (fun p _ hne => (has _ (hΦa _ hne)).1.2)
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  have h4 : MM T x a = (d.factorial : ℝ)⁻¹ * ∑ p ∈ distinctPrimeTuples d (T ^ R), Φ (∏ i, p i) := by
    rw [h1, h3, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
    exact h2
  rw [h4]
  congr 1
  rw [Finset.sum_congr rfl fun p hp => inner_eq hP hθ hKs hθR hT hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_dpt_append d r (T ^ R)]
  simp only [Finset.mul_sum]

end Distinct67.WPD.MMAux
end
end Src_Distinct67_WPD_MM_Ident

section Src_Distinct67_WPD_MM_Reg

open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.MMAux

open Distinct67

theorem Pc_continuous (P : Polynomial ℝ) (θ : ℝ) : Continuous (Pc P θ) := by
  unfold Pc; fun_prop

theorem Pc_bdd (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) : ∃ M, 0 ≤ M ∧ ∀ t, |Pc P θ t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Polynomial.continuous P).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  have h1 : 0 ≤ min (max t 0) θ := le_min (le_max_right _ _) hθ.le
  have h2 : min (max t 0) θ ≤ θ := min_le_right _ _
  have hx : 1 - min (max t 0) θ / θ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · rw [sub_nonneg, div_le_one hθ]; exact h2
    · have := div_nonneg h1 hθ.le; linarith
  have := hM _ hx
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem Pc_eq_zero {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : θ ≤ t) :
    Pc P θ t = 0 := by
  rw [Pc, max_eq_left (hθ.le.trans ht), min_eq_right ht, div_self hθ.ne', sub_self, hP]

theorem ind_measurable : Measurable ind :=
  Measurable.ite (measurableSet_Ici (a := (0 : ℝ))) measurable_const measurable_const

theorem ind_nonneg (t : ℝ) : 0 ≤ ind t := by unfold ind; split_ifs <;> norm_num

theorem ind_le_one (t : ℝ) : ind t ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem ind_of_nonneg {t : ℝ} (ht : 0 ≤ t) : ind t = 1 := if_pos ht

theorem ind_of_neg {t : ℝ} (ht : t < 0) : ind t = 0 := if_neg (not_le.mpr ht)

theorem ind_continuousAt {t : ℝ} (ht : t ≠ 0) : ContinuousAt ind t := by
  rcases lt_or_gt_of_ne ht with h | h
  · have : ind =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      exact ind_of_neg hx
    exact continuousAt_const.congr this.symm
  · have : ind =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      exact ind_of_nonneg (le_of_lt hx)
    exact continuousAt_const.congr this.symm

theorem psi_continuous (r : ℕ) {d : ℕ} (S : Finset (Fin d)) :
    Continuous (fun y : (Fin d → ℝ) × ℝ => psi r S y.1 y.2) := by
  rcases r with _ | _ | r
  · simp only [psi]; fun_prop
  · simp only [psi]; fun_prop
  · simp only [psi]; fun_prop

theorem Hr_continuous (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) {d : ℕ} :
    Continuous (fun y : (Fin d → ℝ) × ℝ => Hr P θ r y.1 y.2) := by
  unfold Hr
  refine continuous_finsetSum _ fun S _ => continuous_const.mul
    (((Pc_continuous P θ).comp ?_).mul (psi_continuous r S))
  exact (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst).add continuous_snd

theorem Hr_eq_zero {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (r : ℕ) {d : ℕ}
    {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) {s : ℝ} (hs : θ ≤ s) : Hr P θ r u s = 0 := by
  unfold Hr
  refine Finset.sum_eq_zero fun S _ => ?_
  have h0 : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  rw [Pc_eq_zero hP hθ (by linarith), zero_mul, mul_zero]

theorem ae_castAdd_of_ae {d r : ℕ} {p : (Fin d → ℝ) → Prop}
    (hp : ∀ᵐ v ∂(volume : Measure (Fin d → ℝ)), p v) :
    ∀ᵐ w ∂(volume : Measure (Fin (d + r) → ℝ)), p (fun i => w (Fin.castAdd r i)) := by
  let L : (Fin (d + r) → ℝ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castAdd r)
  have hsurj : Function.Surjective L :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castAdd_injective d r)
  obtain ⟨c, -, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar
    (volume : Measure (Fin (d + r) → ℝ)) (volume : Measure (Fin d → ℝ)) hsurj
  have hq : QuasiMeasurePreserving L (volume : Measure (Fin (d + r) → ℝ))
      (volume : Measure (Fin d → ℝ)) :=
    ⟨L.continuous_of_finiteDimensional.measurable, by
      rw [hc]; exact Measure.smul_absolutelyContinuous⟩
  exact hq.ae hp

theorem ae_coord_ne_zero {e : ℕ} (k : Fin e) : ∀ᵐ x ∂(volume : Measure (Fin e → ℝ)), x k ≠ 0 := by
  rw [ae_iff]
  have h := Measure.pi_eval_preimage_null (fun _ : Fin e => (volume : Measure ℝ)) (i := k) (s := {0})
    Real.volume_singleton
  have hs : {a : Fin e → ℝ | ¬a k ≠ 0} = Function.eval k ⁻¹' {0} := by
    ext x; simp
  rw [hs]
  exact h

theorem fnRegular_of_mul {e : ℕ} {A B : (Fin e → ℝ) → ℝ} (hAm : Measurable A) {CA : ℝ} (hA : ∀ x, |A x| ≤ CA)
    (hAc : ∀ᵐ x ∂(volume : Measure (Fin e → ℝ)), ContinuousAt A x) (hB : Continuous B) {R : ℝ}
    (hsupp : ∀ x, A x * B x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) : FnRegular (fun x => A x * B x) where
  meas := hAm.mul hB.measurable
  bdd := by
    obtain ⟨MB, hMB⟩ := (isCompact_Icc (a := (0 : Fin e → ℝ)) (b := fun _ => R)).exists_bound_of_continuousOn
      hB.continuousOn
    have hCA : 0 ≤ CA := (abs_nonneg _).trans (hA 0)
    refine ⟨CA * max MB 0, fun x => ?_⟩
    by_cases h : A x * B x = 0
    · rw [h, abs_zero]; exact mul_nonneg hCA (le_max_right _ _)
    · have hx : x ∈ Set.Icc (0 : Fin e → ℝ) (fun _ => R) :=
        ⟨fun i => (hsupp x h i).1, fun i => (hsupp x h i).2⟩
      rw [abs_mul]
      have := hMB x hx
      rw [Real.norm_eq_abs] at this
      exact mul_le_mul (hA x) (this.trans (le_max_left _ _)) (abs_nonneg _) hCA
  supp := ⟨R, hsupp⟩
  ae_cont := hAc.mono fun _ hx => hx.mul hB.continuousAt

theorem Gr_supp {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} {R₀ : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀) (r : ℕ)
    (x : Fin (d + r) → ℝ) (hx : Gr P θ K r x ≠ 0) : ∀ i, 0 ≤ x i ∧ x i ≤ max R₀ θ := by
  unfold Gr at hx
  have hK : K (fun i => x (Fin.castAdd r i)) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hI : ∏ j : Fin r, ind (x (Fin.natAdd d j)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hH : Hr P θ r (fun i => x (Fin.castAdd r i)) (∑ j : Fin r, x (Fin.natAdd d j)) ≠ 0 :=
    right_ne_zero_of_mul hx
  have hu := hR₀ _ hK
  have hv : ∀ j, 0 ≤ x (Fin.natAdd d j) := by
    intro j
    by_contra h
    exact hI (Finset.prod_eq_zero (Finset.mem_univ j) (ind_of_neg (not_le.mp h)))
  have hs : ∑ j : Fin r, x (Fin.natAdd d j) < θ := by
    by_contra h
    exact hH (Hr_eq_zero hP hθ r (fun i => (hu i).1) (not_lt.mp h))
  intro i
  induction i using Fin.addCases with
  | left i => exact ⟨(hu i).1, (hu i).2.trans (le_max_left _ _)⟩
  | right j =>
    refine ⟨hv j, ?_⟩
    have := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ j)
    exact (this.trans hs.le).trans (le_max_right _ _)

theorem Gr_regular {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) (r : ℕ) : FnRegular (Gr P θ K r) := by
  obtain ⟨CK, hCK⟩ := hK.bdd
  obtain ⟨R₀, hR₀⟩ := hK.supp
  have hproj : Continuous (fun x : Fin (d + r) → ℝ => fun i => x (Fin.castAdd r i)) :=
    continuous_pi fun i => continuous_apply _
  have hAm : Measurable (fun x : Fin (d + r) → ℝ =>
      K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) :=
    (hK.meas.comp hproj.measurable).mul
      (Finset.measurable_prod _ fun j _ => ind_measurable.comp (measurable_pi_apply _))
  have hA : ∀ x : Fin (d + r) → ℝ,
      |K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))| ≤ CK := by
    intro x
    rw [abs_mul, Finset.abs_prod]
    have h1 : ∏ j : Fin r, |ind (x (Fin.natAdd d j))| ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => by
        rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _
    calc |K (fun i => x (Fin.castAdd r i))| * ∏ j : Fin r, |ind (x (Fin.natAdd d j))|
        ≤ CK * 1 := mul_le_mul (hCK _) h1 (Finset.prod_nonneg fun j _ => abs_nonneg _)
          ((abs_nonneg _).trans (hCK 0))
      _ = CK := mul_one _
  have hAc : ∀ᵐ x ∂(volume : Measure (Fin (d + r) → ℝ)), ContinuousAt (fun x : Fin (d + r) → ℝ =>
      K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) x := by
    filter_upwards [ae_castAdd_of_ae (r := r) hK.ae_cont,
      ae_all_iff.mpr (fun j : Fin r => ae_coord_ne_zero (Fin.natAdd d j))] with x hx1 hx2
    refine (hx1.comp hproj.continuousAt).mul ?_
    exact tendsto_finsetProd (f := fun j (y : Fin (d + r) → ℝ) => ind (y (Fin.natAdd d j)))
      (a := fun j => ind (x (Fin.natAdd d j))) Finset.univ fun j _ =>
      ContinuousAt.comp (f := fun y : Fin (d + r) → ℝ => y (Fin.natAdd d j)) (g := ind)
        (ind_continuousAt (hx2 j)) (continuous_apply _).continuousAt
  have hB : Continuous (fun x : Fin (d + r) → ℝ =>
      Hr P θ r (fun i => x (Fin.castAdd r i)) (∑ j : Fin r, x (Fin.natAdd d j))) :=
    (Hr_continuous P θ r).comp (f := fun x : Fin (d + r) → ℝ =>
      ((fun i => x (Fin.castAdd r i)), ∑ j : Fin r, x (Fin.natAdd d j)))
      (hproj.prodMk (continuous_finsetSum _ fun j _ => continuous_apply _))
  have hGr : Gr P θ K r = fun x => (K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) *
      Hr P θ r (fun i => x (Fin.castAdd r i)) (∑ j : Fin r, x (Fin.natAdd d j)) := rfl
  have hs := Gr_supp hP hθ hR₀ r
  rw [hGr] at hs ⊢
  exact fnRegular_of_mul hAm hA hAc hB hs

theorem integrable_of_fnRegular {e : ℕ} {F : (Fin e → ℝ) → ℝ} (hF : FnRegular F) : Integrable F := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨R, hR⟩ := hF.supp
  set B : Set (Fin e → ℝ) := Set.Icc 0 (fun _ => R)
  have hgi : Integrable (B.indicator fun _ => C) :=
    (integrableOn_const (μ := volume) (s := B) (C := C) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc
  refine Integrable.mono' hgi hF.meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]; exact hC x
  · have h0 : F x = 0 := by
      by_contra h
      exact hx ⟨fun i => (hR x h i).1, fun i => (hR x h i).2⟩
    rw [Set.indicator_of_notMem hx, h0, norm_zero]

theorem setIntegral_Ici_of_fnRegular {e : ℕ} {F : (Fin e → ℝ) → ℝ} (hF : FnRegular F) :
    ∫ x in Set.Ici (0 : Fin e → ℝ), F x = ∫ x, F x := by
  obtain ⟨R, hR⟩ := hF.supp
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  by_contra h
  exact hx (Set.mem_Ici.mpr fun i => (hR x h i).1)

end Distinct67.WPD.MMAux
end
end Src_Distinct67_WPD_MM_Reg
