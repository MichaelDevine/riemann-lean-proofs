/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer045
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_Distinct67_WPD_MM_Err

open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.MMAux

open Distinct67 Distinct67.WPB.MB

theorem abs_sum_dpt_le (e : ℕ) (Y : ℝ) (ω : Fin e → ℕ → ℝ) (H : (Fin e → ℕ) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ w, |H w| ≤ C) :
    |∑ w ∈ distinctPrimeTuples e Y, (∏ i, ω i (w i)) * H w| ≤
      C * ∏ i, ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, |ω i q| := by
  classical
  calc |∑ w ∈ distinctPrimeTuples e Y, (∏ i, ω i (w i)) * H w|
      ≤ ∑ w ∈ distinctPrimeTuples e Y, |(∏ i, ω i (w i)) * H w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ distinctPrimeTuples e Y, C * ∏ i, |ω i (w i)| := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_mul, Finset.abs_prod, mul_comm]
        exact mul_le_mul_of_nonneg_right (hH w) (Finset.prod_nonneg fun i _ => abs_nonneg _)
    _ ≤ ∑ w ∈ Fintype.piFinset (fun _ : Fin e => (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime),
          C * ∏ i, |ω i (w i)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (by unfold distinctPrimeTuples; exact Finset.filter_subset _ _)
          (fun w _ _ => mul_nonneg hC (Finset.prod_nonneg fun i _ => abs_nonneg _))
    _ = C * ∏ i, ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, |ω i q| := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum]

theorem lam_nonneg (q : ℕ) : 0 ≤ lam q := div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)

theorem sum_lam_le {T R : ℝ} (hT : 1 < T) (hR : 0 ≤ R) :
    ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |lam q| ≤ R * Real.log T + (Real.log 4 + 4) := by
  set N := ⌊T ^ R⌋₊
  have hTR : 1 ≤ T ^ R := Real.one_le_rpow hT.le hR
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hTR)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hM := Zeta23.Cheb.mertensFirst (x := (N : ℝ)) (by exact_mod_cast hN1)
  rw [Nat.floor_natCast] at hM
  have h1 : ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |lam q| ≤
      ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n / n := by
    calc ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |lam q|
        = ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt q / q := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [abs_of_nonneg (lam_nonneg q), lam,
            ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun n _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
          exact Finset.mem_Ioc.mpr ⟨by omega, this.2⟩
  have h2 : Real.log N ≤ R * Real.log T := by
    calc Real.log N ≤ Real.log (T ^ R) := Real.log_le_log hN0 (Nat.floor_le (by linarith))
      _ = R * Real.log T := Real.log_rpow (by linarith) R
  have h3 := (abs_le.mp hM).2
  linarith

def E0 : ℝ := 4 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹

theorem eps_le {q : ℕ} (hq : 2 ≤ q) : |eps q| ≤ 4 * ((q : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hlog0 : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hs : (q : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt q := (Real.sqrt_eq_rpow q).symm
  have hlog : Real.log q ≤ 2 * Real.sqrt q := by
    have := Real.log_le_rpow_div hq0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [hs] at this
    linarith
  have h32 : (q : ℝ) ^ (3 / 2 : ℝ) = q * Real.sqrt q := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq0, Real.rpow_one, hs]
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hspos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hden : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos hq0 (by linarith)
  rw [eps, abs_of_nonneg (div_nonneg hlog0 hden.le), h32, div_le_iff₀ hden]
  have key : 2 * Real.sqrt q ≤ 4 * ((q : ℝ) * Real.sqrt q)⁻¹ * ((q : ℝ) * ((q : ℝ) - 1)) := by
    rw [show 4 * ((q : ℝ) * Real.sqrt q)⁻¹ * ((q : ℝ) * ((q : ℝ) - 1)) = 4 * ((q : ℝ) - 1) / Real.sqrt q by
      field_simp]
    rw [le_div_iff₀ hspos]
    nlinarith [hsq]
  exact hlog.trans key

theorem sum_eps_le (N : ℕ) : ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |eps q| ≤ E0 := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := Real.summable_nat_rpow_inv.mpr (by norm_num)
  calc ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |eps q|
      ≤ ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, 4 * ((q : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        Finset.sum_le_sum fun q hq => eps_le (Finset.mem_filter.mp hq).2.two_le
    _ = 4 * ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, ((q : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [Finset.mul_sum]
    _ ≤ E0 := by
        unfold E0
        refine mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun n _ => ?_) (by norm_num)
        exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem prod_add_sub_prod {e : ℕ} (a b : Fin e → ℝ) :
    (∏ i, (a i + b i)) - ∏ i, a i =
      ∑ t ∈ (Finset.univ.powerset).erase ∅, ∏ i, (if i ∈ t then b i else a i) := by
  classical
  have h1 : ∏ i, (a i + b i) = ∏ i, (b i + a i) := by simp_rw [add_comm]
  rw [h1, Finset.prod_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

theorem err_tendsto (e : ℕ) (δ : Fin e → ℕ → ℝ) {E : ℝ}
    (hδ : ∀ i N, ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |δ i q| ≤ E)
    (G : (Fin e → ℝ) → ℝ) {C : ℝ} (hG : ∀ x, |G x| ≤ C) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ e * ∑ w ∈ distinctPrimeTuples e (T ^ R),
      ((∏ i, (lam (w i) + δ i (w i))) - ∏ i, lam (w i)) * G (fun i => un T (w i))) atTop (nhds 0) := by
  classical
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have hC : 0 ≤ C := (abs_nonneg _).trans (hG 0)
  have hE : 0 ≤ E := (Finset.sum_nonneg fun q _ => abs_nonneg _).trans (hδ ⟨0, he⟩ 0)
  set c0 : ℝ := Real.log 4 + 4 with hc0
  have hc0pos : 0 ≤ c0 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith

  have hbound : ∀ T : ℝ, 1 < T →
      ‖(Real.log T)⁻¹ ^ e * ∑ w ∈ distinctPrimeTuples e (T ^ R),
        ((∏ i, (lam (w i) + δ i (w i))) - ∏ i, lam (w i)) * G (fun i => un T (w i))‖ ≤
      2 ^ e * (C * E) * ((Real.log T)⁻¹ * ((Real.log T)⁻¹ * (E + 1 + c0) + R) ^ (e - 1)) := by
    intro T hT
    have hL : 0 < Real.log T := Real.log_pos hT
    set B : ℝ := R * Real.log T + c0 with hB
    have hB0 : 0 ≤ B := add_nonneg (mul_nonneg hR hL.le) hc0pos
    set M : ℝ := E + 1 + B with hM
    have hEM : E ≤ M := by linarith
    have hBM : B ≤ M := by linarith

    have hexp : ∑ w ∈ distinctPrimeTuples e (T ^ R),
        ((∏ i, (lam (w i) + δ i (w i))) - ∏ i, lam (w i)) * G (fun i => un T (w i)) =
        ∑ t ∈ (Finset.univ.powerset).erase ∅, ∑ w ∈ distinctPrimeTuples e (T ^ R),
          (∏ i, (if i ∈ t then δ i (w i) else lam (w i))) * G (fun i => un T (w i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [prod_add_sub_prod (fun i => lam (w i)) (fun i => δ i (w i)), Finset.sum_mul]
    have hterm : ∀ t ∈ (Finset.univ.powerset).erase ∅,
        |∑ w ∈ distinctPrimeTuples e (T ^ R),
          (∏ i, (if i ∈ t then δ i (w i) else lam (w i))) * G (fun i => un T (w i))| ≤
        C * (E * M ^ (e - 1)) := by
      intro t ht
      have ht0 : t ≠ ∅ := Finset.ne_of_mem_erase ht
      obtain ⟨i₁, hi₁⟩ := Finset.nonempty_iff_ne_empty.mpr ht0
      have h1 := abs_sum_dpt_le e (T ^ R) (fun i q => if i ∈ t then δ i q else lam q)
        (fun w => G (fun i => un T (w i))) hC (fun w => hG _)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
      set a : Fin e → ℝ := fun i => ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
        |if i ∈ t then δ i q else lam q| with ha
      have ha0 : ∀ i, 0 ≤ a i := fun i => Finset.sum_nonneg fun q _ => abs_nonneg _
      have haM : ∀ i, a i ≤ M := by
        intro i
        by_cases hi : i ∈ t
        · simp only [ha, hi, if_true]; exact (hδ i _).trans hEM
        · simp only [ha, hi, if_false]; exact (sum_lam_le hT hR).trans hBM
      have ha1 : a i₁ ≤ E := by simp only [ha, hi₁, if_true]; exact hδ i₁ _
      show ∏ i, a i ≤ E * M ^ (e - 1)
      rw [Fintype.prod_eq_mul_prod_compl i₁]
      have hcard : ({i₁}ᶜ : Finset (Fin e)).card = e - 1 := by
        rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      have h2 : ∏ i ∈ ({i₁}ᶜ : Finset (Fin e)), a i ≤ M ^ (e - 1) := by
        calc ∏ i ∈ ({i₁}ᶜ : Finset (Fin e)), a i ≤ ∏ _i ∈ ({i₁}ᶜ : Finset (Fin e)), M :=
              Finset.prod_le_prod (fun i _ => ha0 i) fun i _ => haM i
          _ = M ^ (e - 1) := by rw [Finset.prod_const, hcard]
      exact mul_le_mul ha1 h2 (Finset.prod_nonneg fun i _ => ha0 i) hE
    have hsum : |∑ t ∈ (Finset.univ.powerset).erase ∅, ∑ w ∈ distinctPrimeTuples e (T ^ R),
          (∏ i, (if i ∈ t then δ i (w i) else lam (w i))) * G (fun i => un T (w i))| ≤
        2 ^ e * (C * (E * M ^ (e - 1))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      have hc : (((Finset.univ : Finset (Fin e)).powerset.erase ∅).card : ℝ) ≤ 2 ^ e := by
        have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin e)).powerset) (a := ∅)
        rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at this
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg hC (mul_nonneg hE (pow_nonneg (by linarith) _)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hL.le) _), hexp]
    have hLM : (Real.log T)⁻¹ ^ e * M ^ (e - 1) =
        (Real.log T)⁻¹ * ((Real.log T)⁻¹ * (E + 1 + c0) + R) ^ (e - 1) := by
      have he' : e = (e - 1) + 1 := by omega
      rw [show (Real.log T)⁻¹ * (E + 1 + c0) + R = (Real.log T)⁻¹ * M by
        rw [hM, hB]; field_simp; ring]
      conv_lhs => rw [he', pow_succ]
      rw [mul_pow, Nat.add_sub_cancel]
      ring
    calc (Real.log T)⁻¹ ^ e * |∑ t ∈ (Finset.univ.powerset).erase ∅, ∑ w ∈ distinctPrimeTuples e (T ^ R),
          (∏ i, (if i ∈ t then δ i (w i) else lam (w i))) * G (fun i => un T (w i))|
        ≤ (Real.log T)⁻¹ ^ e * (2 ^ e * (C * (E * M ^ (e - 1)))) :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg (inv_nonneg.mpr hL.le) _)
      _ = 2 ^ e * (C * E) * ((Real.log T)⁻¹ ^ e * M ^ (e - 1)) := by ring
      _ = _ := by rw [hLM]

  have hinv : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun T : ℝ =>
      2 ^ e * (C * E) * ((Real.log T)⁻¹ * ((Real.log T)⁻¹ * (E + 1 + c0) + R) ^ (e - 1))) atTop (nhds 0) := by
    have h1 : Tendsto (fun T : ℝ => (Real.log T)⁻¹ * (E + 1 + c0) + R) atTop (nhds (0 * (E + 1 + c0) + R)) :=
      (hinv.mul_const _).add_const R
    have h2 := (hinv.mul (h1.pow (e - 1))).const_mul (2 ^ e * (C * E))
    simpa using h2
  exact squeeze_zero_norm' ((eventually_gt_atTop 1).mono hbound) hlim

theorem sum_dl_le (d : ℕ) {e : ℕ} (i : Fin e) (N : ℕ) :
    ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, |dl d i q| ≤ E0 := by
  refine le_trans (Finset.sum_le_sum fun q _ => ?_) (sum_eps_le N)
  unfold dl
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem part_tendsto {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀)
    (hθR : θ ≤ R) (hR₀R : R₀ ≤ R) (r : ℕ) :
    Tendsto (fun T => (Real.log T)⁻¹ ^ (d + r) * ∑ w ∈ distinctPrimeTuples (d + r) (T ^ R),
        (∏ i, (lam (w i) + dl d i (w i))) * Gr P θ K r (fun i => un T (w i))) atTop
      (nhds (∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P θ K r x)) := by
  have hG := Gr_regular hP hθ hK r
  have hM := mertens_all (d + r) (Gr P θ K r) hG R
    (fun x hx i => (Gr_supp hP hθ hR₀ r x hx i).2.trans (max_le hR₀R hθR))
  obtain ⟨C, hC⟩ := hG.bdd
  have hE := err_tendsto (d + r) (fun i q => dl d i q) (fun i N => sum_dl_le d i N) (Gr P θ K r) hC
    (R := R) (by linarith)
  have := hM.add hE
  rw [add_zero] at this
  refine this.congr fun T => ?_
  simp only [msum]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [lam]
  ring

end Distinct67.WPD.MMAux
end
end Src_Distinct67_WPD_MM_Err

section Src_Distinct67_WPD_MM_Integral

open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.MMAux

open Distinct67

def eA (d r : ℕ) : (Fin d → ℝ) × (Fin r → ℝ) ≃ᵐ (Fin (d + r) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin r => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (d + r) => ℝ) finSumFinEquiv)

theorem eA_apply (d r : ℕ) (x : (Fin d → ℝ) × (Fin r → ℝ)) : eA d r x = Fin.append x.1 x.2 := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    simp [eA, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  | right j =>
    simp [eA, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]

theorem eA_mp (d r : ℕ) : MeasurePreserving (eA d r) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (d + r) => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ Fin r => ℝ))

theorem integral_append {d r : ℕ} {F : (Fin (d + r) → ℝ) → ℝ} (hF : Integrable F) :
    Integrable (fun u : Fin d → ℝ => ∫ v : Fin r → ℝ, F (Fin.append u v)) ∧
      ∫ w, F w = ∫ u : Fin d → ℝ, ∫ v : Fin r → ℝ, F (Fin.append u v) := by
  have hmp := eA_mp d r
  have hFe : Integrable (F ∘ eA d r) ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin r → ℝ))) :=
    (hmp.integrable_comp_emb (eA d r).measurableEmbedding).mpr hF
  have hcomp : (F ∘ eA d r) = fun x => F (Fin.append x.1 x.2) := by
    funext x; simp only [Function.comp_apply, eA_apply]
  rw [hcomp] at hFe
  refine ⟨hFe.integral_prod_left, ?_⟩
  rw [← hmp.integral_comp' F]
  simp_rw [eA_apply]
  exact integral_prod (fun x : (Fin d → ℝ) × (Fin r → ℝ) => F (Fin.append x.1 x.2)) hFe

theorem integral_fin0 (H : (Fin 0 → ℝ) → ℝ) : ∫ v : Fin 0 → ℝ, H v = H 0 := by
  rw [MeasureTheory.volume_pi, Measure.pi_of_empty _ 0, integral_dirac]

theorem integral_fin1 (H : (Fin 1 → ℝ) → ℝ) : ∫ v : Fin 1 → ℝ, H v = ∫ t : ℝ, H (fun _ => t) := by
  have h := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integral_comp' H
  refine h.symm.trans ?_
  congr 1

theorem integral_fin2 (H : (Fin 2 → ℝ) → ℝ) :
    ∫ v : Fin 2 → ℝ, H v = ∫ z : ℝ × ℝ, H (Fin.cons z.1 (Fin.cons z.2 finZeroElim)) := by
  have h := ((volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm _).integral_comp' H
  rw [← h, MeasurableEquiv.piFinTwo_symm_apply]

theorem ind_mul_eq_indicator {f : ℝ → ℝ} {θ : ℝ} (hf : ∀ t, θ < t → f t = 0) :
    (fun t => ind t * f t) = (Set.Icc 0 θ).indicator f := by
  funext t
  by_cases h0 : 0 ≤ t
  · by_cases h1 : t ≤ θ
    · rw [Set.indicator_of_mem (show t ∈ Set.Icc 0 θ from ⟨h0, h1⟩), ind_of_nonneg h0, one_mul]
    · rw [Set.indicator_of_notMem (fun h => h1 h.2), hf t (not_le.mp h1), mul_zero]
  · rw [Set.indicator_of_notMem (fun h => h0 h.1), ind_of_neg (not_le.mp h0), zero_mul]

theorem integral_ind_mul {f : ℝ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (hf : ∀ t, θ < t → f t = 0) :
    ∫ t, ind t * f t = ∫ t in (0 : ℝ)..θ, f t := by
  rw [ind_mul_eq_indicator hf, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hθ]

theorem integrable_ind_mul {f : ℝ → ℝ} (hf : Continuous f) {θ : ℝ} (hf0 : ∀ t, θ < t → f t = 0) :
    Integrable (fun t => ind t * f t) := by
  rw [ind_mul_eq_indicator hf0]
  exact (hf.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem integrable_ind2 {g : ℝ → ℝ} (hg : Continuous g) {θ M : ℝ} (hg0 : ∀ t, θ ≤ t → g t = 0)
    (hM : ∀ t, |g t| ≤ M) : Integrable (fun z : ℝ × ℝ => ind z.1 * ind z.2 * g (z.1 + z.2)) := by
  set B : Set (ℝ × ℝ) := Set.Icc (0, 0) (θ, θ) with hB
  have hgi : Integrable (B.indicator fun _ => M) :=
    (integrableOn_const (μ := volume) (s := B) (C := M) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc
  have hmeas : Measurable (fun z : ℝ × ℝ => ind z.1 * ind z.2 * g (z.1 + z.2)) :=
    ((ind_measurable.comp measurable_fst).mul (ind_measurable.comp measurable_snd)).mul
      (hg.measurable.comp (measurable_fst.add measurable_snd))
  refine Integrable.mono' hgi hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  have hmem : z ∈ B ↔ (0 ≤ z.1 ∧ 0 ≤ z.2) ∧ (z.1 ≤ θ ∧ z.2 ≤ θ) := by
    simp only [hB, Set.mem_Icc, Prod.le_def]
  by_cases hz : z ∈ B
  · rw [Set.indicator_of_mem hz, abs_mul, abs_mul, abs_of_nonneg (ind_nonneg _), abs_of_nonneg (ind_nonneg _)]
    have h1 := ind_le_one z.1
    have h2 := ind_le_one z.2
    have h3 := hM (z.1 + z.2)
    have h4 := ind_nonneg z.1
    have h5 := ind_nonneg z.2
    calc ind z.1 * ind z.2 * |g (z.1 + z.2)| ≤ 1 * 1 * |g (z.1 + z.2)| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact mul_le_mul h1 h2 h5 zero_le_one
      _ ≤ M := by rw [one_mul, one_mul]; exact h3
  · rw [Set.indicator_of_notMem hz]
    have h0 : ind z.1 * ind z.2 * g (z.1 + z.2) = 0 := by
      by_cases h1 : 0 ≤ z.1
      · by_cases h2 : 0 ≤ z.2
        · have h3 : θ ≤ z.1 + z.2 := by
            by_contra h
            replace h := not_le.mp h
            exact hz ((hmem).mpr ⟨⟨h1, h2⟩, by linarith, by linarith⟩)
          rw [hg0 _ h3, mul_zero]
        · rw [ind_of_neg (not_le.mp h2), mul_zero, zero_mul]
      · rw [ind_of_neg (not_le.mp h1), zero_mul, zero_mul]
    rw [h0, abs_zero]

theorem Pc_shift_continuous (P : Polynomial ℝ) (θ s : ℝ) : Continuous (fun t => Pc P θ (s + t)) :=
  (Pc_continuous P θ).comp (continuous_const.add continuous_id)

theorem integral_Pc_shift {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in (0 : ℝ)..θ, Pc P θ (s + t) = ∫ t in Set.Ioi s, Ptilde P θ t := by
  rw [intervalIntegral.integral_comp_add_left (fun t => Pc P θ t) s, add_zero]
  symm
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc s (s + θ)) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self ?_]
  · rw [← intervalIntegral.integral_of_le (by linarith)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact Pc_eq hP hθ (hs.trans ht.1)
  · rintro t ⟨ht1, ht2⟩
    simp only [Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht1 ht2
    have := ht2 ht1
    simp only [Ptilde]
    rw [if_neg (fun h => by linarith [h.2])]

theorem integral_term1 {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {s : ℝ} (hs : 0 ≤ s)
    (ub : ℝ) :
    ∫ t, ind t * (Pc P θ (s + t) * (1 - ub - t / 2)) =
      (1 - ub) * (∫ t in (0 : ℝ)..θ, Pc P θ (s + t)) - 1 / 2 * ∫ t in (0 : ℝ)..θ, t * Pc P θ (s + t) := by
  rw [integral_ind_mul hθ.le (fun t ht => by rw [Pc_eq_zero hP hθ (by linarith), zero_mul])]
  have hc := Pc_shift_continuous P θ s
  have e : (fun t => Pc P θ (s + t) * (1 - ub - t / 2)) =
      fun t => (1 - ub) * Pc P θ (s + t) - 1 / 2 * (t * Pc P θ (s + t)) := by
    funext t; ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · exact Continuous.intervalIntegrable (μ := volume) (u := fun t => (1 - ub) * Pc P θ (s + t))
      (continuous_const.mul hc) 0 θ
  · exact Continuous.intervalIntegrable (μ := volume) (u := fun t => 1 / 2 * (t * Pc P θ (s + t)))
      (continuous_const.mul (continuous_id.mul hc)) 0 θ

theorem integral_term2 {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z : ℝ × ℝ, ind z.1 * ind z.2 * (Pc P θ (s + (z.1 + z.2)) * 1) =
      ∫ t in (0 : ℝ)..θ, t * Pc P θ (s + t) := by
  set g : ℝ → ℝ := fun t => Pc P θ (s + t) with hg
  have hgc : Continuous g := Pc_shift_continuous P θ s
  have hg0 : ∀ t, θ ≤ t → g t = 0 := fun t ht => Pc_eq_zero hP hθ (by linarith)
  obtain ⟨M, -, hM⟩ := Pc_bdd P hθ
  have hint : Integrable (fun z : ℝ × ℝ => ind z.1 * ind z.2 * g (z.1 + z.2)) :=
    integrable_ind2 hgc hg0 (fun t => hM _)
  have e0 : (fun z : ℝ × ℝ => ind z.1 * ind z.2 * (Pc P θ (s + (z.1 + z.2)) * 1)) =
      fun z : ℝ × ℝ => ind z.1 * ind z.2 * g (z.1 + z.2) := by
    funext z; rw [mul_one]
  rw [e0]
  have hprod := integral_prod (fun z : ℝ × ℝ => ind z.1 * ind z.2 * g (z.1 + z.2)) hint
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl, hprod]
  set Ψ : ℝ → ℝ := fun a => ∫ b in (0 : ℝ)..θ, g (a + b) with hΨ
  have hinner : ∀ a : ℝ, ∫ b, ind a * ind b * g (a + b) = ind a * Ψ a := by
    intro a
    have e1 : (fun b => ind a * ind b * g (a + b)) = fun b => ind a * (ind b * g (a + b)) := by
      funext b; ring
    rw [e1, integral_const_mul]
    by_cases ha : 0 ≤ a
    · rw [integral_ind_mul hθ.le (fun b hb => hg0 (a + b) (by linarith))]
    · rw [ind_of_neg (not_le.mp ha), zero_mul, zero_mul]
  simp only [hinner]
  have hΨ0 : ∀ a, θ < a → Ψ a = 0 := by
    intro a ha
    simp only [hΨ]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun b hb => ?_), intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hθ.le] at hb
    exact hg0 _ (by linarith [hb.1])
  rw [integral_ind_mul hθ.le hΨ0]
  have hΨΦ : Set.EqOn Ψ (fun a => ∫ t in a..θ, g t) (Set.uIcc 0 θ) := by
    intro a ha
    rw [Set.uIcc_of_le hθ.le] at ha
    simp only [hΨ]
    rw [intervalIntegral.integral_comp_add_left g a, add_zero,
      ← intervalIntegral.integral_add_adjacent_intervals (b := θ) (hgc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)]
    have h0 : ∫ t in θ..a + θ, g t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => ?_), intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le (by linarith [ha.1])] at ht
      exact hg0 t ht.1
    rw [h0, add_zero]
  rw [intervalIntegral.integral_congr hΨΦ]
  have hderiv : ∀ x ∈ Set.uIcc 0 θ, HasDerivAt (fun a => ∫ t in a..θ, g t) (-g x) x := fun x _ =>
    intervalIntegral.integral_hasDerivAt_left (hgc.intervalIntegrable _ _) (hgc.stronglyMeasurableAtFilter _ _)
      hgc.continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := θ)
    (u := fun a => ∫ t in a..θ, g t) (u' := fun x => -g x) (v := fun x => x) (v' := fun _ => 1) hderiv
    (fun x _ => hasDerivAt_id' x) (hgc.neg.intervalIntegrable _ _) intervalIntegrable_const
  simp only [mul_one, intervalIntegral.integral_same, zero_mul, mul_zero, sub_zero, zero_sub] at hibp
  rw [hibp]
  simp only [neg_mul, intervalIntegral.integral_neg, neg_neg]
  exact intervalIntegral.integral_congr fun t _ => mul_comm _ _

def Jr (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∫ v : Fin r → ℝ, (∏ j, ind (v j)) * Hr P θ r u (∑ j, v j)

theorem Jr_zero (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (u : Fin d → ℝ) : Jr P θ 0 u = Hr P θ 0 u 0 := by
  rw [Jr, integral_fin0]
  simp

theorem Jr_one (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (u : Fin d → ℝ) :
    Jr P θ 1 u = ∫ t, ind t * Hr P θ 1 u t := by
  rw [Jr, integral_fin1]
  simp

theorem Jr_two (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (u : Fin d → ℝ) :
    Jr P θ 2 u = ∫ z : ℝ × ℝ, ind z.1 * ind z.2 * Hr P θ 2 u (z.1 + z.2) := by
  rw [Jr, integral_fin2]
  simp [Fin.prod_univ_two, Fin.sum_univ_two]

theorem Jr_one_eq {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ} {u : Fin d → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    Jr P θ 1 u = ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
      ∫ t, ind t * (Pc P θ (∑ i ∈ S, u i + t) * (1 - ∑ i ∈ Sᶜ, u i - t / 2)) := by
  rw [Jr_one]
  unfold Hr
  simp only [psi, Finset.mul_sum]
  rw [integral_finsetSum _ (fun S _ => ?_)]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [← integral_const_mul]
    congr 1; funext t; ring
  · have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
    have hc : Continuous (fun t => (-1 : ℝ) ^ S.card *
        (Pc P θ (∑ i ∈ S, u i + t) * (1 - ∑ i ∈ Sᶜ, u i - t / 2))) :=
      continuous_const.mul ((Pc_shift_continuous P θ _).mul (by fun_prop))
    exact integrable_ind_mul hc (θ := θ) (fun t ht => by rw [Pc_eq_zero hP hθ (by linarith)]; ring)

theorem Jr_two_eq {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ} {u : Fin d → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    Jr P θ 2 u = ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
      ∫ z : ℝ × ℝ, ind z.1 * ind z.2 * (Pc P θ (∑ i ∈ S, u i + (z.1 + z.2)) * 1) := by
  rw [Jr_two]
  unfold Hr
  simp only [psi, Finset.mul_sum]
  obtain ⟨M, -, hM⟩ := Pc_bdd P hθ
  rw [integral_finsetSum _ (fun S _ => ?_)]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [← integral_const_mul]
    congr 1; funext t; ring
  · have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
    have hc : Continuous (fun t => (-1 : ℝ) ^ S.card * (Pc P θ (∑ i ∈ S, u i + t) * 1)) :=
      continuous_const.mul ((Pc_shift_continuous P θ _).mul continuous_const)
    refine integrable_ind2 hc (θ := θ) (M := M) (fun t ht => by rw [Pc_eq_zero hP hθ (by linarith)]; ring)
      (fun t => ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, mul_one]
    exact hM _

theorem J_identity {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ} {u : Fin d → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    Jr P θ 0 u + Jr P θ 1 u + 1 / 2 * Jr P θ 2 u = Dd P θ d u := by
  rw [Jr_zero, Jr_one_eq hP hθ hu, Jr_two_eq hP hθ hu, Dd, Hr, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  simp only [psi]
  rw [integral_term1 hP hθ hs, integral_term2 hP hθ hs]
  rw [integral_Pc_shift hP hθ hs, add_zero, ← Pc_eq hP hθ hs]
  ring

theorem Gr_append_eq (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (K : (Fin d → ℝ) → ℝ) (r : ℕ) (u : Fin d → ℝ)
    (v : Fin r → ℝ) :
    Gr P θ K r (Fin.append u v) = K u * ((∏ j, ind (v j)) * Hr P θ r u (∑ j, v j)) := by
  simp only [Gr, Fin.append_left, Fin.append_right]
  ring

theorem integral_Gr {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) (r : ℕ) :
    Integrable (fun u : Fin d → ℝ => K u * Jr P θ r u) ∧
      ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P θ K r x = ∫ u : Fin d → ℝ, K u * Jr P θ r u := by
  have hG := Gr_regular hP hθ hK r
  obtain ⟨h1, h2⟩ := integral_append (integrable_of_fnRegular hG)
  have he : (fun u : Fin d → ℝ => ∫ v : Fin r → ℝ, Gr P θ K r (Fin.append u v)) =
      fun u => K u * Jr P θ r u := by
    funext u
    simp only [Gr_append_eq]
    rw [integral_const_mul]
    rfl
  rw [he] at h1 h2
  exact ⟨h1, (setIntegral_Ici_of_fnRegular hG).trans h2⟩

theorem integral_identity {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) :
    ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P θ K r x =
      ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u := by
  have hI := fun r => integral_Gr hP hθ hK r
  obtain ⟨R₀, hR₀⟩ := hK.supp
  calc ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), Gr P θ K r x
      = ∑ r ∈ Finset.range 3, ∫ u : Fin d → ℝ, (r.factorial : ℝ)⁻¹ * (K u * Jr P θ r u) :=
        Finset.sum_congr rfl fun r _ => by rw [(hI r).2, integral_const_mul]
    _ = ∫ u : Fin d → ℝ, ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * (K u * Jr P θ r u) :=
        (integral_finsetSum _ fun r _ => (hI r).1.const_mul _).symm
    _ = ∫ u in Set.Ici (0 : Fin d → ℝ), ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * (K u * Jr P θ r u) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
        have hK0 : K u = 0 := by
          by_contra h
          exact hu (Set.mem_Ici.mpr fun i => (hR₀ u h i).1)
        simp [hK0]
    _ = ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u := by
        refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
        have hu' : ∀ i, 0 ≤ u i := fun i => Set.mem_Ici.mp hu i
        rw [← J_identity hP hθ hu']
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
        ring

end Distinct67.WPD.MMAux
end
end Src_Distinct67_WPD_MM_Integral

section Src_Distinct67_WPD_MM_Main

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPD

theorem mm_mertens (P : Polynomial ℝ) (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ)
    (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) :
    Tendsto (fun T => MM T (molCoef P θ T) (kernCoef d K T)) atTop
      (nhds ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u)) := by
  obtain ⟨R₀', hR₀'⟩ := hK.supp
  set R₀ : ℝ := max R₀' 0 with hR₀def
  have hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀ := fun u hu i =>
    ⟨(hR₀' u hu i).1, (hR₀' u hu i).2.trans (le_max_left _ _)⟩
  have hR₀0 : 0 ≤ R₀ := le_max_right _ _
  set R : ℝ := ((d : ℝ) + 1) * max R₀ θ with hRdef
  have hm0 : 0 ≤ max R₀ θ := hR₀0.trans (le_max_left _ _)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hle : max R₀ θ ≤ R := by
    rw [hRdef]; nlinarith
  have hθR : θ ≤ R := (le_max_right _ _).trans hle
  have hR₀R : R₀ ≤ R := (le_max_left _ _).trans hle
  have hdR : (d : ℝ) * R₀ ≤ R := by
    rw [hRdef]
    have : (d : ℝ) * R₀ ≤ (d : ℝ) * max R₀ θ := mul_le_mul_of_nonneg_left (le_max_left _ _) hd0
    nlinarith
  have hlim := ((tendsto_finsetSum (Finset.range 3) fun r _ =>
    (MMAux.part_tendsto hP hθ hK hR₀ hθR hR₀R r).const_mul ((r.factorial : ℝ)⁻¹)).const_mul
      ((d.factorial : ℝ)⁻¹))
  rw [← MMAux.integral_identity hP hθ hK]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T hT
  exact (MMAux.MM_eq hP hθ hKs (fun u hu i => (hR₀ u hu i).2) hθR hdR hT).symm

end Distinct67.WPD
end
end Src_Distinct67_WPD_MM_Main

section Src_Distinct67_WPD_Xu_Approx

open MeasureTheory Filter Topology
open scoped BigOperators ContDiff

noncomputable section

namespace Distinct67.WPD.XuAux

theorem abs_clamp_sub_le (lo hi a b : ℝ) : |max lo (min hi a) - max lo (min hi b)| ≤ |a - b| := by
  have h1 : |min hi a - min hi b| ≤ |a - b| := by
    have := abs_min_sub_min_le_max hi a hi b
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))] at this
  have h2 : |max lo (min hi a) - max lo (min hi b)| ≤ |min hi a - min hi b| := by
    have := abs_max_sub_max_le_max lo (min hi a) lo (min hi b)
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (min hi a - min hi b))] at this
  exact h2.trans h1

def clampC (C x : ℝ) : ℝ := max (-C) (min C x)

theorem abs_clampC_le {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : |clampC C x| ≤ C := by
  unfold clampC
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampC_of_abs_le {C x : ℝ} (h : |x| ≤ C) : clampC C x = x := by
  unfold clampC
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem abs_sub_clampC_le {C k : ℝ} (hk : |k| ≤ C) (x : ℝ) : |k - clampC C x| ≤ |k - x| := by
  calc |k - clampC C x| = |clampC C k - clampC C x| := by rw [clampC_of_abs_le hk]
    _ ≤ |k - x| := abs_clamp_sub_le _ _ _ _

theorem continuous_clampC (C : ℝ) : Continuous (clampC C) :=
  continuous_const.max (continuous_const.min continuous_id)

def cutoff (ψ ψ' : ℝ) {d : ℕ} (u : Fin d → ℝ) : ℝ := max 0 (min 1 ((ψ' - ∑ i, u i) / (ψ' - ψ)))

theorem cutoff_nonneg (ψ ψ' : ℝ) {d : ℕ} (u : Fin d → ℝ) : 0 ≤ cutoff ψ ψ' u := le_max_left _ _

theorem cutoff_le_one (ψ ψ' : ℝ) {d : ℕ} (u : Fin d → ℝ) : cutoff ψ ψ' u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem abs_cutoff_le_one (ψ ψ' : ℝ) {d : ℕ} (u : Fin d → ℝ) : |cutoff ψ ψ' u| ≤ 1 := by
  rw [abs_of_nonneg (cutoff_nonneg _ _ _)]
  exact cutoff_le_one _ _ _

theorem cutoff_eq_one {ψ ψ' : ℝ} (hψ : ψ < ψ') {d : ℕ} {u : Fin d → ℝ} (hu : ∑ i, u i ≤ ψ) :
    cutoff ψ ψ' u = 1 := by
  unfold cutoff
  have h : 1 ≤ (ψ' - ∑ i, u i) / (ψ' - ψ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [min_eq_left h, max_eq_right zero_le_one]

theorem sum_lt_of_cutoff_ne_zero {ψ ψ' : ℝ} (hψ : ψ < ψ') {d : ℕ} {u : Fin d → ℝ}
    (hu : cutoff ψ ψ' u ≠ 0) : ∑ i, u i < ψ' := by
  by_contra h
  push Not at h
  apply hu
  unfold cutoff
  have h1 : (ψ' - ∑ i, u i) / (ψ' - ψ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans h1)

theorem continuous_cutoff (ψ ψ' : ℝ) (d : ℕ) : Continuous (cutoff ψ ψ' (d := d)) := by
  unfold cutoff
  exact continuous_const.max (continuous_const.min
    ((continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)).div_const _))

theorem cutoff_perm (ψ ψ' : ℝ) {d : ℕ} (σ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) :
    cutoff ψ ψ' (u ∘ σ) = cutoff ψ ψ' u := by
  unfold cutoff
  rw [show ∑ i, (u ∘ σ) i = ∑ i, u i from Equiv.sum_comp σ u]

theorem abs_cutoff_sub_le {ψ ψ' : ℝ} (hψ : ψ < ψ') {d : ℕ} (x y : Fin d → ℝ) :
    |cutoff ψ ψ' x - cutoff ψ ψ' y| ≤ |∑ i, x i - ∑ i, y i| / (ψ' - ψ) := by
  unfold cutoff
  refine (abs_clamp_sub_le _ _ _ _).trans (le_of_eq ?_)
  rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < ψ' - ψ)]
  congr 1
  rw [← abs_neg]
  congr 1
  ring

def symmAvg {d : ℕ} (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), g (u ∘ σ)

theorem card_perm_eq (d : ℕ) : ((Finset.univ : Finset (Equiv.Perm (Fin d))).card : ℝ) = d.factorial := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem symmAvg_perm {d : ℕ} (g : (Fin d → ℝ) → ℝ) (τ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) :
    symmAvg g (u ∘ τ) = symmAvg g u := by
  unfold symmAvg
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul]
  rfl

theorem symmAvg_of_symm {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : FnSymm g) (u : Fin d → ℝ) : symmAvg g u = g u := by
  unfold symmAvg
  simp only [hg _ u, Finset.sum_const, nsmul_eq_mul, card_perm_eq]
  have : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  field_simp

theorem abs_symmAvg_le {d : ℕ} {g : (Fin d → ℝ) → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C) (u : Fin d → ℝ) :
    |symmAvg g u| ≤ C := by
  unfold symmAvg
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [abs_mul, abs_of_pos (inv_pos.mpr hf)]
  have h1 : |∑ σ : Equiv.Perm (Fin d), g (u ∘ σ)| ≤ d.factorial * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun (σ : Equiv.Perm (Fin d)) _ => hg (u ∘ σ)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_perm_eq]
  calc (d.factorial : ℝ)⁻¹ * |∑ σ : Equiv.Perm (Fin d), g (u ∘ σ)| ≤ (d.factorial : ℝ)⁻¹ * (d.factorial * C) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hf.le)
    _ = C := by field_simp

theorem norm_comp_perm_le {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) : ‖x ∘ σ‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x (σ i)

theorem symmAvg_lip {d : ℕ} {g : (Fin d → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) (x y : Fin d → ℝ) :
    |symmAvg g x - symmAvg g y| ≤ L * ‖x - y‖ := by
  unfold symmAvg
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hf)]
  have h1 : |∑ σ : Equiv.Perm (Fin d), (g (x ∘ σ) - g (y ∘ σ))| ≤ d.factorial * (L * ‖x - y‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => L * ‖x - y‖) fun σ _ => ?_).trans (le_of_eq ?_)
    · exact (hg _ _).trans (mul_le_mul_of_nonneg_left (by
        have : x ∘ σ - y ∘ σ = (x - y) ∘ σ := rfl
        rw [this]; exact norm_comp_perm_le σ _) hL)
    · rw [Finset.sum_const, nsmul_eq_mul, card_perm_eq]
  calc (d.factorial : ℝ)⁻¹ * |∑ σ : Equiv.Perm (Fin d), (g (x ∘ σ) - g (y ∘ σ))|
      ≤ (d.factorial : ℝ)⁻¹ * (d.factorial * (L * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hf.le)
    _ = L * ‖x - y‖ := by field_simp

theorem continuous_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) : Continuous fun u : Fin d → ℝ => u ∘ σ :=
  continuous_pi fun i => continuous_apply (σ i)

theorem continuous_symmAvg {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) : Continuous (symmAvg g) := by
  unfold symmAvg
  exact continuous_const.mul (continuous_finsetSum _ fun σ _ => hg.comp (continuous_comp_perm σ))

theorem piCongrLeft_symm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ.symm) u = u ∘ σ := by
  funext b
  rw [MeasurableEquiv.coe_piCongrLeft]
  have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin d => ℝ) σ.symm u (σ b)
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem integral_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (h : (Fin d → ℝ) → ℝ) :
    ∫ u, h (u ∘ σ) = ∫ u, h u := by
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) σ.symm
  rw [← hp.integral_comp' h]
  simp only [piCongrLeft_symm_apply]

theorem integrable_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) {h : (Fin d → ℝ) → ℝ} (hh : Integrable h) :
    Integrable fun u => h (u ∘ σ) := by
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) σ.symm
  have := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hh
  simpa only [Function.comp_def, piCongrLeft_symm_apply] using this

theorem ae_coord_ne_zero (d : ℕ) : ∀ᵐ u ∂(volume : Measure (Fin d → ℝ)), ∀ i, u i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have hs : LinearMap.ker (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro h
    have : (Pi.single i 1 : Fin d → ℝ) ∈ LinearMap.ker (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ) :=
      h ▸ Submodule.mem_top
    simp at this
  have h0 := Measure.addHaar_submodule (volume : Measure (Fin d → ℝ)) _ hs
  rw [ae_iff]
  convert h0 using 2
  ext u
  simp

theorem integrable_of_bdd {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : Measurable F) {C R : ℝ} (hC : ∀ u, |F u| ≤ C)
    (hR : ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) : Integrable F := by
  have h := integrableOn_Ici_of_bdd (G := F) hF.aestronglyMeasurable (C := C) (R := R) (fun x _ => hC x) hR
  refine h.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  by_contra hne
  exact hx fun i => (hR x hne i).1

theorem FnRegular.integrable {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) : Integrable F := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨R, hR⟩ := hF.supp
  exact integrable_of_bdd hF.meas hC hR

theorem eVariationOn_Ici_le {F : ℝ → ℝ} {L b : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hlip : ∀ t s, 0 ≤ t → 0 ≤ s → |F t - F s| ≤ L * |t - s|) (hconst : ∀ t, b ≤ t → F t = F b) :
    eVariationOn F (Set.Ici 0) ≤ ENNReal.ofReal (L * b) := by
  have heq : Set.EqOn F (F ∘ fun t => min t b) (Set.Ici 0) := by
    intro t _
    simp only [Function.comp]
    rcases le_total t b with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hconst t h]
  rw [eVariationOn.eq_of_eqOn heq]
  have h1 : eVariationOn (F ∘ fun t => min t b) (Set.Ici 0) ≤ eVariationOn F (Set.Icc 0 b) :=
    eVariationOn.comp_le_of_monotoneOn F _ (fun x _ y _ hxy => min_le_min_right b hxy)
      (fun t ht => ⟨le_min ht hb, min_le_right _ _⟩)
  have hLip : LipschitzOnWith (Real.toNNReal L) F (Set.Icc 0 b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL]
    exact hlip x y hx.1 hy.1
  have h2 := hLip.comp_eVariationOn_le (g := id) (s := Set.Icc 0 b) (Set.mapsTo_id _)
  rw [Function.comp_id, eVariationOn_id_Icc, sub_zero] at h2
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul hL]
  rfl

theorem norm_cons_sub_le {e : ℕ} (t s : ℝ) (v : Fin e → ℝ) :
    ‖(Fin.cons t v : Fin (e + 1) → ℝ) - Fin.cons s v‖ ≤ |t - s| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Real.norm_eq_abs]
  · simp

theorem cons_mem_Ici {e : ℕ} {t : ℝ} (ht : 0 ≤ t) (v : Fin e → ℝ) :
    (Fin.cons t v : Fin (e + 1) → ℝ) ∈ Set.Ici 0 ↔ ∀ i, 0 ≤ v i := by
  simp only [Set.mem_Ici, Pi.le_def, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
  exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

theorem mem_Ici_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) :
    u ∘ σ ∈ Set.Ici 0 ↔ u ∈ Set.Ici 0 := by
  simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply, Function.comp]
  exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩

def approxK {d : ℕ} (ψ ψ' C : ℝ) (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  Set.indicator (Set.Ici 0) fun u => symmAvg (fun x => clampC C (g x)) u * cutoff ψ ψ' u

theorem exists_approx {e : ℕ} {ψ ψ' : ℝ} (hψψ' : ψ < ψ') (K : (Fin (e + 1) → ℝ) → ℝ) (hK : FnRegular K)
    (hKs : FnSymm K) (hKψ : ∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ) {C : ℝ} (hC : ∀ u, |K u| ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₁ : (Fin (e + 1) → ℝ) → ℝ, FnRegular K₁ ∧ FnSymm K₁ ∧ (∀ u, |K₁ u| ≤ C) ∧
      (∀ u, K₁ u ≠ 0 → ∑ i, u i ≤ ψ') ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ (v : Fin e → ℝ) (t s : ℝ), 0 ≤ t → 0 ≤ s →
        |K₁ (Fin.cons t v) - K₁ (Fin.cons s v)| ≤ L * |t - s|) ∧
      ∫ u, |K u - K₁ u| ≤ δ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hψ' : 0 < ψ' - ψ := by linarith
  have hKi : Integrable K := FnRegular.integrable hK

  obtain ⟨g, hg_supp, hg_smooth, hg_err⟩ :=
    MemLp.exist_eLpNorm_sub_le (μ := (volume : Measure (Fin (e + 1) → ℝ))) (p := 1) ENNReal.one_ne_top le_rfl
      (memLp_one_iff_integrable.mpr hKi) hδ
  have hg_cont : Continuous g := hg_smooth.continuous
  have hgi : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hKg : ∫ u, |K u - g u| ≤ δ := by
    rw [eLpNorm_one_eq_lintegral_enorm (hKi.sub hgi).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hKi.sub hgi)] at hg_err
    have := (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hg_err
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using this
  obtain ⟨Lg, hLg⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hg_supp hg_smooth (by simp)
  have hglip : ∀ x y, |g x - g y| ≤ (Lg : ℝ) * ‖x - y‖ := fun x y => by
    have := hLg.dist_le_mul x y
    rwa [Real.dist_eq, dist_eq_norm] at this

  set gt : (Fin (e + 1) → ℝ) → ℝ := fun x => clampC C (g x) with hgt
  set gs := symmAvg gt with hgs
  have hgt_lip : ∀ x y, |gt x - gt y| ≤ (Lg : ℝ) * ‖x - y‖ := fun x y =>
    (abs_clamp_sub_le _ _ _ _).trans (hglip x y)
  have hgs_bdd : ∀ u, |gs u| ≤ C := abs_symmAvg_le fun x => abs_clampC_le hC0 _
  have hgs_lip := symmAvg_lip (NNReal.coe_nonneg Lg) hgt_lip
  have hgs_cont : Continuous gs := continuous_symmAvg ((continuous_clampC C).comp hg_cont)
  set F : (Fin (e + 1) → ℝ) → ℝ := fun u => gs u * cutoff ψ ψ' u with hF
  have hF_cont : Continuous F := hgs_cont.mul (continuous_cutoff ψ ψ' (e + 1))
  have hF_bdd : ∀ u, |F u| ≤ C := fun u => by
    simp only [hF, abs_mul]
    have := mul_le_mul (hgs_bdd u) (abs_cutoff_le_one ψ ψ' u) (abs_nonneg _) hC0
    linarith
  set K₁ := approxK ψ ψ' C g with hK₁
  have hK₁F : K₁ = Set.indicator (Set.Ici 0) F := rfl
  have hK₁_bdd : ∀ u, |K₁ u| ≤ C := fun u => by
    rw [hK₁F]
    by_cases hu : u ∈ Set.Ici 0
    · rw [Set.indicator_of_mem hu]; exact hF_bdd u
    · rw [Set.indicator_of_notMem hu, abs_zero]; exact hC0
  have hK₁_ne : ∀ u, K₁ u ≠ 0 → u ∈ Set.Ici 0 ∧ ∑ i, u i < ψ' := fun u hu => by
    rw [hK₁F] at hu
    have hmem : u ∈ Set.Ici 0 := by
      by_contra h
      exact hu (Set.indicator_of_notMem h _)
    rw [Set.indicator_of_mem hmem] at hu
    exact ⟨hmem, sum_lt_of_cutoff_ne_zero hψψ' (right_ne_zero_of_mul hu)⟩
  have hK₁_supp : ∀ u, K₁ u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ ψ' := fun u hu i => by
    obtain ⟨h1, h2⟩ := hK₁_ne u hu
    have hi : u i ≤ ∑ j, u j := Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i)
    exact ⟨h1 i, by linarith⟩
  have hK₁_meas : Measurable K₁ := hF_cont.measurable.indicator measurableSet_Ici
  have hK₁i : Integrable K₁ := integrable_of_bdd hK₁_meas hK₁_bdd hK₁_supp
  refine ⟨K₁, ⟨hK₁_meas, ⟨C, hK₁_bdd⟩, ⟨ψ', hK₁_supp⟩, ?_⟩, ?_, hK₁_bdd,
    fun u hu => (hK₁_ne u hu).2.le, ⟨Lg + C / (ψ' - ψ), by positivity, ?_⟩, ?_⟩
  ·
    filter_upwards [ae_coord_ne_zero (e + 1)] with u hu
    by_cases hpos : ∀ i, 0 < u i
    · have hU : IsOpen {x : Fin (e + 1) → ℝ | ∀ i, 0 < x i} := by
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
      have hev : F =ᶠ[𝓝 u] K₁ := Filter.eventually_of_mem (hU.mem_nhds hpos) fun x hx => by
        rw [hK₁F, Set.indicator_of_mem (show x ∈ Set.Ici 0 from fun i => (hx i).le)]
      exact hF_cont.continuousAt.congr hev
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      have hi' : u i < 0 := lt_of_le_of_ne hi (hu i)
      have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 u] K₁ :=
        Filter.eventually_of_mem ((isOpen_lt (continuous_apply i) continuous_const).mem_nhds hi')
          fun x hx => by
            have hx' : x ∉ Set.Ici 0 := fun h => absurd ((Set.mem_Ici.mp h : (0 : Fin (e + 1) → ℝ) ≤ x) i)
              (not_le.mpr hx)
            rw [hK₁F, Set.indicator_of_notMem hx']
      exact continuousAt_const.congr hev
  ·
    intro σ u
    rw [hK₁F]
    by_cases hu : u ∈ Set.Ici 0
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((mem_Ici_perm σ u).mpr hu)]
      simp only [hF, hgs, symmAvg_perm, cutoff_perm]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h => hu ((mem_Ici_perm σ u).mp h))]
  ·
    intro v t s ht hs
    rw [hK₁F]
    by_cases hv : ∀ i, 0 ≤ v i
    · rw [Set.indicator_of_mem ((cons_mem_Ici ht v).mpr hv), Set.indicator_of_mem ((cons_mem_Ici hs v).mpr hv)]
      set x : Fin (e + 1) → ℝ := Fin.cons t v
      set y : Fin (e + 1) → ℝ := Fin.cons s v
      have hxy : ‖x - y‖ ≤ |t - s| := norm_cons_sub_le t s v
      have hsum : ∑ i, x i - ∑ i, y i = t - s := by
        simp only [x, y]
        rw [Fin.sum_cons, Fin.sum_cons]
        ring
      have e1 : F x - F y = (gs x - gs y) * cutoff ψ ψ' x + gs y * (cutoff ψ ψ' x - cutoff ψ ψ' y) := by
        simp only [hF]; ring
      rw [e1]
      have h1 : |(gs x - gs y) * cutoff ψ ψ' x| ≤ Lg * |t - s| := by
        rw [abs_mul]
        calc |gs x - gs y| * |cutoff ψ ψ' x| ≤ (Lg * ‖x - y‖) * 1 :=
              mul_le_mul (hgs_lip x y) (abs_cutoff_le_one _ _ _) (abs_nonneg _)
                (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
          _ ≤ Lg * |t - s| := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hxy (NNReal.coe_nonneg _)
      have h2 : |gs y * (cutoff ψ ψ' x - cutoff ψ ψ' y)| ≤ C / (ψ' - ψ) * |t - s| := by
        rw [abs_mul]
        have h3 := abs_cutoff_sub_le hψψ' x y
        rw [hsum] at h3
        calc |gs y| * |cutoff ψ ψ' x - cutoff ψ ψ' y| ≤ C * (|t - s| / (ψ' - ψ)) :=
              mul_le_mul (hgs_bdd y) h3 (abs_nonneg _) hC0
          _ = C / (ψ' - ψ) * |t - s| := by ring
      calc |(gs x - gs y) * cutoff ψ ψ' x + gs y * (cutoff ψ ψ' x - cutoff ψ ψ' y)|
          ≤ |(gs x - gs y) * cutoff ψ ψ' x| + |gs y * (cutoff ψ ψ' x - cutoff ψ ψ' y)| := abs_add_le _ _
        _ ≤ Lg * |t - s| + C / (ψ' - ψ) * |t - s| := add_le_add h1 h2
        _ = (Lg + C / (ψ' - ψ)) * |t - s| := by ring
    · rw [Set.indicator_of_notMem (fun h => hv ((cons_mem_Ici ht v).mp h)),
        Set.indicator_of_notMem (fun h => hv ((cons_mem_Ici hs v).mp h)), sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (abs_nonneg _)
  ·
    have hpt : ∀ u, |K u - K₁ u| ≤
        ((e + 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), |K (u ∘ σ) - g (u ∘ σ)| := by
      intro u
      have hf : (0 : ℝ) < (e + 1).factorial := by exact_mod_cast Nat.factorial_pos (e + 1)
      have hstep : |K u - K₁ u| ≤ |K u - gs u| := by
        rw [hK₁F]
        by_cases hu : u ∈ Set.Ici 0
        · rw [Set.indicator_of_mem hu]
          by_cases hK0 : K u = 0
          · rw [hK0, zero_sub, zero_sub, abs_neg, abs_neg]
            simp only [hF, abs_mul]
            have := abs_cutoff_le_one ψ ψ' u
            have h0 := abs_nonneg (gs u)
            nlinarith
          · rw [show F u = gs u by simp only [hF, cutoff_eq_one hψψ' (hKψ u hK0), mul_one]]
        · have hK0 : K u = 0 := by
            by_contra h
            obtain ⟨R, hR⟩ := hK.supp
            exact hu fun i => (hR u h i).1
          rw [Set.indicator_of_notMem hu, hK0, sub_zero, zero_sub, abs_neg, abs_zero]
          exact abs_nonneg _
      have hKu : K u = ((e + 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), K (u ∘ σ) :=
        (symmAvg_of_symm hKs u).symm
      refine hstep.trans ?_
      rw [hKu]
      simp only [hgs, symmAvg]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hf)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun σ _ => ?_)) (inv_nonneg.mpr hf.le)
      exact abs_sub_clampC_le (hC _) _
    have hint : ∀ σ : Equiv.Perm (Fin (e + 1)), Integrable fun u => |K (u ∘ σ) - g (u ∘ σ)| := fun σ =>
      integrable_comp_perm σ (h := fun u => |K u - g u|) (hKi.sub hgi).abs
    have hR : Integrable fun u =>
        ((e + 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), |K (u ∘ σ) - g (u ∘ σ)| :=
      (integrable_finsetSum _ fun σ _ => hint σ).const_mul _
    calc ∫ u, |K u - K₁ u| ≤ ∫ u, ((e + 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), |K (u ∘ σ) - g (u ∘ σ)| :=
          integral_mono (hKi.sub hK₁i).abs hR hpt
      _ = ((e + 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (e + 1)), ∫ u, |K u - g u| := by
          rw [integral_const_mul, integral_finsetSum _ fun σ _ => hint σ]
          congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          exact integral_comp_perm σ (fun u => |K u - g u|)
      _ = ∫ u, |K u - g u| := by
          rw [Finset.sum_const, nsmul_eq_mul, card_perm_eq]
          have : ((e + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (e + 1)).ne'
          field_simp
      _ ≤ δ := hKg

end Distinct67.WPD.XuAux
end
end Src_Distinct67_WPD_Xu_Approx

section Src_Distinct67_WPD_Xu_Coef

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.XuAux

theorem un_nonneg' {T : ℝ} (hT : 1 < T) (p : ℕ) : 0 ≤ un T p :=
  div_nonneg (Real.log_natCast_nonneg p) (Real.log_pos hT).le

theorem prod_un_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ ∏ p ∈ n.primeFactors, un T p :=
  Finset.prod_nonneg fun p _ => un_nonneg' hT p

theorem sort_getD {s : Finset ℕ} {d : ℕ} (h : s.card = d) (i : Fin d) :
    (s.sort (· ≤ ·)).getD i 0 = s.orderEmbOfFin h i := by
  rw [Finset.orderEmbOfFin_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [Finset.length_sort, h]; exact i.2), Option.getD_some]
  rfl

theorem kernCoef_of {d : ℕ} (F : (Fin d → ℝ) → ℝ) (T : ℝ) {n : ℕ} (hn : Squarefree n)
    (hc : n.primeFactors.card = d) :
    kernCoef d F T n =
      (∏ p ∈ n.primeFactors, un T p) * F (fun i => un T (n.primeFactors.orderEmbOfFin hc i)) := by
  unfold kernCoef
  rw [if_pos ⟨hn, hc⟩]
  congr 2
  funext i
  rw [sort_getD hc]

theorem kernCoef_of_not {d : ℕ} (F : (Fin d → ℝ) → ℝ) (T : ℝ) {n : ℕ}
    (hn : ¬ (Squarefree n ∧ n.primeFactors.card = d)) : kernCoef d F T n = 0 := by
  unfold kernCoef
  rw [if_neg hn]

theorem kernCoef_ne_zero {d : ℕ} {F : (Fin d → ℝ) → ℝ} {T : ℝ} {n : ℕ} (h : kernCoef d F T n ≠ 0) :
    ∃ (_ : Squarefree n) (hc : n.primeFactors.card = d),
      F (fun i => un T (n.primeFactors.orderEmbOfFin hc i)) ≠ 0 := by
  by_cases hs : Squarefree n ∧ n.primeFactors.card = d
  · refine ⟨hs.1, hs.2, fun h0 => h ?_⟩
    rw [kernCoef_of F T hs.1 hs.2, h0, mul_zero]
  · exact absurd (kernCoef_of_not F T hs) h

theorem symm_enum {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnSymm F) {s : Finset ℕ} (h : s.card = d)
    (x : Fin d → ℕ) (hx : Function.Injective x) (hxs : ∀ i, x i ∈ s) (g : ℕ → ℝ) :
    F (fun i => g (s.orderEmbOfFin h i)) = F (fun i => g (x i)) := by
  have hbij : Function.Bijective (fun i : Fin d => (⟨x i, hxs i⟩ : s)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => hx (congrArg Subtype.val hab), ?_⟩
    simp [h]
  let τ : Equiv.Perm (Fin d) := (Equiv.ofBijective _ hbij).trans (s.orderIsoOfFin h).symm.toEquiv
  have hτ : ∀ i, s.orderEmbOfFin h (τ i) = x i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [τ]
  rw [← hF τ]
  congr 1
  funext i
  simp [hτ]

theorem squarefree_prod_tuple {d : ℕ} (x : Fin d → ℕ) (hx : Function.Injective x) (hxp : ∀ i, (x i).Prime) :
    Squarefree (∏ i, x i) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij => ?_) fun i _ => (hxp i).prime.squarefree
  simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hxp i) (hxp j)).mpr (hx.ne hij)

theorem kernCoef_tuple {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnSymm F) (T : ℝ) (x : Fin d → ℕ)
    (hx : Function.Injective x) (hxp : ∀ i, (x i).Prime) :
    kernCoef d F T (∏ i, x i) = (∏ i, un T (x i)) * F (fun i => un T (x i)) := by
  classical
  have hpf := WPB.WK.primeFactors_tuple x hx hxp
  have hc : (∏ i, x i).primeFactors.card = d := by
    rw [hpf, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  rw [kernCoef_of F T (squarefree_prod_tuple x hx hxp) hc,
    symm_enum hF hc x hx (fun i => by rw [hpf]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  congr 1
  rw [hpf, Finset.prod_image (fun a _ b _ hab => hx hab)]

theorem sum_orderEmb_un {s : Finset ℕ} {d : ℕ} (h : s.card = d) (T : ℝ) :
    ∑ i, un T (s.orderEmbOfFin h i) = ∑ p ∈ s, un T p := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s h]
  rw [Finset.sum_map]
  rfl

theorem prod_orderEmb {s : Finset ℕ} {d : ℕ} (h : s.card = d) (g : ℕ → ℝ) :
    ∏ i, g (s.orderEmbOfFin h i) = ∏ p ∈ s, g p := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s h]
  rw [Finset.prod_map]
  rfl

theorem prod_orderEmb_nat {s : Finset ℕ} {d : ℕ} (h : s.card = d) :
    ∏ i, s.orderEmbOfFin h i = ∏ p ∈ s, p := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s h]
  rw [Finset.prod_map]
  rfl

theorem sum_un_primeFactors {T : ℝ} {n : ℕ} (hn : Squarefree n) :
    ∑ p ∈ n.primeFactors, un T p = Real.log n / Real.log T := by
  unfold un
  rw [← Finset.sum_div, ← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  congr 2
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

theorem kernCoef_supp {d : ℕ} {F : (Fin d → ℝ) → ℝ} {h : ℝ} (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) {T : ℝ}
    (hT : 1 < T) {n : ℕ} (hn : kernCoef d F T n ≠ 0) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ h ∧ n.primeFactors.card = d := by
  obtain ⟨hsq, hc, hF0⟩ := kernCoef_ne_zero hn
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hsum := hFh _ hF0
  rw [sum_orderEmb_un hc, sum_un_primeFactors hsq, div_le_iff₀ (Real.log_pos hT)] at hsum
  refine ⟨Nat.one_le_iff_ne_zero.mpr hn0, ?_, hc⟩
  rw [Real.le_rpow_iff_log_le (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by linarith)]
  exact hsum

theorem kernCoef_mem_Icc {d : ℕ} {F : (Fin d → ℝ) → ℝ} {h : ℝ} (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) {T : ℝ}
    (hT : 1 < T) {n : ℕ} (hn : kernCoef d F T n ≠ 0) : n ∈ Finset.Icc 1 ⌊T ^ h⌋₊ := by
  obtain ⟨h1, h2, _⟩ := kernCoef_supp hFh hT hn
  exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩

theorem kernCoef_add {d : ℕ} {F F₁ F₂ : (Fin d → ℝ) → ℝ} (h : ∀ u, F u = F₁ u + F₂ u) (T : ℝ) (n : ℕ) :
    kernCoef d F T n = kernCoef d F₁ T n + kernCoef d F₂ T n := by
  unfold kernCoef
  split_ifs
  · rw [h]; ring
  · ring

theorem Xpoly_eq_sum {a : ℕ → ℝ} {S : Finset ℕ} (ha : ∀ n, a n ≠ 0 → n ∈ S) (s : ℂ) :
    Xpoly a s = ∑ n ∈ S, (a n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold Xpoly
  refine tsum_eq_sum fun n hn => ?_
  have : a n = 0 := by
    by_contra h
    exact hn (ha n h)
  rw [this]
  simp

def polyOf (d : ℕ) (F : (Fin d → ℝ) → ℝ) (h : ℝ) : DPoly := ⟨kernCoef d F, h⟩

theorem eval_eq_Xpoly {d : ℕ} {F : (Fin d → ℝ) → ℝ} {h : ℝ} (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) {T : ℝ}
    (hT : 1 < T) (s : ℂ) : (polyOf d F h).eval T s = Xpoly (kernCoef d F T) s := by
  rw [Xpoly_eq_sum (S := Finset.Icc 1 ⌊T ^ h⌋₊) (fun n hn => kernCoef_mem_Icc hFh hT hn)]
  rfl

theorem Xpoly_add {d : ℕ} {F F₁ F₂ : (Fin d → ℝ) → ℝ} (h : ∀ u, F u = F₁ u + F₂ u) {ψ : ℝ}
    (hF₁ : ∀ u, F₁ u ≠ 0 → ∑ i, u i ≤ ψ) (hF₂ : ∀ u, F₂ u ≠ 0 → ∑ i, u i ≤ ψ) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Xpoly (kernCoef d F T) s = Xpoly (kernCoef d F₁ T) s + Xpoly (kernCoef d F₂ T) s := by
  have hF : ∀ u, F u ≠ 0 → ∑ i, u i ≤ ψ := by
    intro u hu
    rw [h] at hu
    by_cases h1 : F₁ u = 0
    · rw [h1, zero_add] at hu
      exact hF₂ u hu
    · exact hF₁ u h1
  rw [Xpoly_eq_sum (S := Finset.Icc 1 ⌊T ^ ψ⌋₊) (fun n hn => kernCoef_mem_Icc hF hT hn),
    Xpoly_eq_sum (S := Finset.Icc 1 ⌊T ^ ψ⌋₊) (fun n hn => kernCoef_mem_Icc hF₁ hT hn),
    Xpoly_eq_sum (S := Finset.Icc 1 ⌊T ^ ψ⌋₊) (fun n hn => kernCoef_mem_Icc hF₂ hT hn),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [kernCoef_add h T n]
  push_cast
  ring

theorem hasKernel {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) (hFs : FnSymm F) {h : ℝ}
    (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) : (polyOf d F h).HasKernel (Kern.single d F) d where
  deg r hr u := WPB.WK.single_f_ne F (by omega) u
  klen r u hu := by
    by_cases hr : r = d
    · subst hr
      rw [WPB.WK.single_f_self] at hu
      exact hFh u hu
    · exact absurd (WPB.WK.single_f_ne F hr u) hu
  k1 T n hn := by
    obtain ⟨_, hc, _⟩ := kernCoef_ne_zero hn
    exact hc.le
  k2 := by
    obtain ⟨C, hC⟩ := hF.bdd
    refine ⟨C, fun T hT n => ?_⟩
    have hP := prod_un_nonneg hT n
    show |kernCoef d F T n| ≤ _
    by_cases hs : Squarefree n ∧ n.primeFactors.card = d
    · rw [kernCoef_of F T hs.1 hs.2, abs_mul, abs_of_nonneg hP, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) hP
    · rw [kernCoef_of_not F T hs, abs_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hC 0)) hP
  k3 T _ r p hp hpp := by
    show kernCoef d F T (∏ i, p i) = _
    by_cases hr : r = d
    · subst hr
      rw [kernCoef_tuple hFs T p hp.injective hpp, WPB.WK.single_f_self]
    · rw [WPB.WK.single_f_ne F hr, mul_zero]
      by_contra hne
      obtain ⟨_, hc, _⟩ := kernCoef_ne_zero hne
      rw [WPB.WK.primeFactors_tuple p hp.injective hpp, Finset.card_image_of_injective _ hp.injective,
        Finset.card_univ, Fintype.card_fin] at hc
      exact hr hc

theorem condN_of {e : ℕ} {F : (Fin (e + 1) → ℝ) → ℝ} (hF : FnRegular F) (hFs : FnSymm F) {h : ℝ} (hh : h < 1)
    (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) {B L : ℝ} (hB : ∀ u, |F u| ≤ B) (hL : 0 ≤ L)
    (hlip : ∀ (v : Fin e → ℝ) (t s : ℝ), 0 ≤ t → 0 ≤ s → |F (Fin.cons t v) - F (Fin.cons s v)| ≤ L * |t - s|)
    {T : ℝ} (hT : 1 < T) : CondN h (e + 1) (B + L) T (kernCoef (e + 1) F T) where
  supp n hn := by
    obtain ⟨h1, h2, h3⟩ := kernCoef_supp hFh hT hn
    exact ⟨h1, h2, h3.le⟩
  bdd n := by
    have hP := prod_un_nonneg hT n
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    by_cases hs : Squarefree n ∧ n.primeFactors.card = e + 1
    · rw [kernCoef_of F T hs.1 hs.2, abs_mul, abs_of_nonneg hP, mul_comm (B + L)]
      exact mul_le_mul_of_nonneg_left ((hB _).trans (by linarith)) hP
    · rw [kernCoef_of_not F T hs, abs_zero]
      exact mul_nonneg (by linarith) hP
  bv m hm := by
    classical
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    obtain ⟨R, hR⟩ := hF.supp

    have hfar : ∀ (v : Fin e → ℝ) (t : ℝ), 1 ≤ t → F (Fin.cons t v) = 0 := by
      intro v t ht
      by_contra hne
      have hs := hFh _ hne
      have hv : ∀ i, 0 ≤ v i := fun i => by
        have := (hR _ hne i.succ).1
        simpa using this
      rw [Fin.sum_cons] at hs
      have : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv i
      linarith
    by_cases hs : Squarefree m ∧ m.primeFactors.card = e
    · obtain ⟨hsq, hc⟩ := hs
      set q : Fin e → ℕ := fun i => m.primeFactors.orderEmbOfFin hc i with hq
      set v : Fin e → ℝ := fun i => un T (q i) with hv
      set c : ℝ := ∏ i, un T (q i) with hcdef
      have hq_mem : ∀ i, q i ∈ m.primeFactors := fun i => Finset.orderEmbOfFin_mem _ _ _
      have hq_prime : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (hq_mem i)
      have hq_inj : Function.Injective q := (m.primeFactors.orderEmbOfFin hc).injective
      have hq_prod : ∏ i, q i = m := by
        rw [hq, prod_orderEmb_nat hc]
        exact Nat.prod_primeFactors_of_squarefree hsq
      have hv0 : ∀ i, 0 ≤ v i := fun i => un_nonneg' hT _
      have hc0 : 0 ≤ c := Finset.prod_nonneg fun i _ => hv0 i

      have hval : ∀ p, p.Prime → ¬ p ∣ m →
          kernCoef (e + 1) F T (p * m) = un T p * (c * F (Fin.cons (un T p) v)) := by
        intro p hp hpm
        set x : Fin (e + 1) → ℕ := Fin.cons p q with hx
        have hx_inj : Function.Injective x := by
          refine Fin.cons_injective_iff.mpr ⟨?_, hq_inj⟩
          rintro ⟨i, hi⟩
          apply hpm
          rw [← hi]
          exact Nat.dvd_of_mem_primeFactors (hq_mem i)
        have hx_prime : ∀ i, (x i).Prime := fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [x] using hp
          · simpa [x] using hq_prime j
        have hprod : ∏ i, x i = p * m := by
          rw [hx, Fin.prod_cons, hq_prod]
        have hux : (fun i => un T (x i)) = Fin.cons (un T p) v := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [x]
          · simp [x, v]
        rw [← hprod, kernCoef_tuple hFs T x hx_inj hx_prime, hux, Fin.prod_cons]
        ring

      have hwit : ∀ t s, 0 ≤ t → 0 ≤ s →
          |c * F (Fin.cons t v) - c * F (Fin.cons s v)| ≤ L * |t - s| ∧ |c * F (Fin.cons t v)| ≤ B := by
        intro t s ht hs
        by_cases hz : ∀ t, 0 ≤ t → F (Fin.cons t v) = 0
        · rw [hz t ht, hz s hs]
          simp only [mul_zero, sub_self, abs_zero]
          exact ⟨mul_nonneg hL (abs_nonneg _), hB0⟩
        · push Not at hz
          obtain ⟨t₀, ht₀, hF0⟩ := hz
          have hsv : ∑ i, v i ≤ h := by
            have := hFh _ hF0
            rw [Fin.sum_cons] at this
            linarith
          have hc1 : c ≤ 1 := by
            refine Finset.prod_le_one₀ (fun i _ => hv0 i) fun i _ => ?_
            have : v i ≤ ∑ j, v j := Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ i)
            show v i ≤ 1
            linarith
          constructor
          · rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
            calc c * |F (Fin.cons t v) - F (Fin.cons s v)| ≤ 1 * (L * |t - s|) :=
                  mul_le_mul hc1 (hlip v t s ht hs) (abs_nonneg _) zero_le_one
              _ = L * |t - s| := one_mul _
          · rw [abs_mul, abs_of_nonneg hc0]
            calc c * |F (Fin.cons t v)| ≤ 1 * B := mul_le_mul hc1 (hB _) (abs_nonneg _) zero_le_one
              _ = B := one_mul _
      refine ⟨fun t => c * F (Fin.cons t v), fun t ht => ((hwit t t ht ht).2).trans (by linarith), ?_, ?_⟩
      · refine (eVariationOn_Ici_le (L := L) (b := 1) hL zero_le_one (fun t s ht hs => (hwit t s ht hs).1)
          (fun t ht => by simp only [hfar v t ht, hfar v 1 le_rfl])).trans ?_
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · intro p hp hpm
        rw [hval p hp hpm]
    · refine ⟨fun _ => 0, fun t _ => by simp only [abs_zero]; linarith, ?_, fun p hp hpm => ?_⟩
      · refine (eVariationOn_Ici_le (L := 0) (b := 0) le_rfl le_rfl (fun t s _ _ => by simp)
          (fun t _ => rfl)).trans ?_
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [mul_zero]
        by_contra hne
        obtain ⟨hsq, hc, _⟩ := kernCoef_ne_zero hne
        apply hs
        have hm0 : m ≠ 0 := by omega
        have hpf : (p * m).primeFactors = insert p m.primeFactors := by
          rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors, Finset.insert_eq]
        have hpn : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
        rw [hpf, Finset.card_insert_of_notMem hpn] at hc
        exact ⟨hsq.of_mul_right, by omega⟩

theorem pairT2_single {d : ℕ} (F : (Fin d → ℝ) → ℝ) (r : ℕ) (w : Fin (r + 1) → ℝ) :
    pairT2 (Kern.single d F) (Kern.single d F) r w = 0 := by
  unfold pairT2
  by_cases h1 : r + 1 = d
  · have h2 : r ≠ d := by omega
    rw [WPB.WK.single_f_ne F h2]
    ring
  · rw [WPB.WK.single_f_ne F h1]
    ring

theorem pairTerm_single_ne {d : ℕ} (F : (Fin d → ℝ) → ℝ) {r : ℕ} (hr : r ≠ d) :
    pairTerm (Kern.single d F) (Kern.single d F) r = 0 := by
  have h1 : ∀ u, pairT1 (Kern.single d F) (Kern.single d F) r u = 0 := fun u => by
    simp [pairT1, WPB.WK.single_f_ne F hr]
  simp [pairTerm, h1, pairT2_single]

theorem pairing_single {d : ℕ} (F : (Fin d → ℝ) → ℝ) :
    pairing (Kern.single d F) (Kern.single d F) =
      (d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), (∏ i, u i) * (F u * F u) := by
  unfold pairing
  rw [tsum_eq_single d fun r hr => pairTerm_single_ne F hr]
  simp [pairTerm, pairT1, pairT2_single, WPB.WK.single_f_self]

theorem pairing_single_le {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) (hFs : FnSymm F) {B : ℝ}
    (hB : ∀ u, |F u| ≤ B) (hF1 : ∀ u, F u ≠ 0 → ∑ i, u i ≤ 1) :
    pairing (Kern.single d F) (Kern.single d F) ≤ B * ∫ u, |F u| := by
  obtain ⟨R, hR⟩ := hF.supp
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hreg := Kern.regular_single d hF hFs
  have hint1 : IntegrableOn (fun u : Fin d → ℝ => (∏ i, u i) * (F u * F u)) (Set.Ici 0) := by
    have := integrableOn_pairT1 hreg hreg d
    refine this.congr_fun (fun u _ => ?_) measurableSet_Ici
    simp [pairT1, WPB.WK.single_f_self]
  have hFi : Integrable F := FnRegular.integrable hF
  have hpt : ∀ u, (∏ i, u i) * (F u * F u) ≤ B * |F u| := by
    intro u
    by_cases h0 : F u = 0
    · rw [h0]; simp
    · have hu0 : ∀ i, 0 ≤ u i := fun i => (hR u h0 i).1
      have hs := hF1 u h0
      have hu1 : ∀ i, u i ≤ 1 := fun i =>
        (Finset.single_le_sum (fun j _ => hu0 j) (Finset.mem_univ i)).trans hs
      have hp0 : 0 ≤ ∏ i, u i := Finset.prod_nonneg fun i _ => hu0 i
      have hp1 : ∏ i, u i ≤ 1 := Finset.prod_le_one₀ (fun i _ => hu0 i) fun i _ => hu1 i
      have hsq : F u * F u ≤ B * |F u| := by
        rw [← abs_mul_abs_self]
        exact mul_le_mul_of_nonneg_right (hB u) (abs_nonneg _)
      have hsq0 : 0 ≤ F u * F u := mul_self_nonneg _
      calc (∏ i, u i) * (F u * F u) ≤ 1 * (F u * F u) := mul_le_mul_of_nonneg_right hp1 hsq0
        _ ≤ B * |F u| := by rw [one_mul]; exact hsq
  have hnn : 0 ≤ ∫ u in Set.Ici (0 : Fin d → ℝ), (∏ i, u i) * (F u * F u) := by
    refine setIntegral_nonneg measurableSet_Ici fun u hu => ?_
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hu i) (mul_self_nonneg _)
  have h1 : ∫ u in Set.Ici (0 : Fin d → ℝ), (∏ i, u i) * (F u * F u) ≤
      ∫ u in Set.Ici (0 : Fin d → ℝ), B * |F u| :=
    setIntegral_mono_on hint1 (hFi.abs.const_mul B).integrableOn measurableSet_Ici fun u _ => hpt u
  have h2 : ∫ u in Set.Ici (0 : Fin d → ℝ), B * |F u| ≤ ∫ u, B * |F u| :=
    setIntegral_le_integral (hFi.abs.const_mul B) (Eventually.of_forall fun u =>
      mul_nonneg hB0 (abs_nonneg _))
  rw [pairing_single]
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hf1 : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hfi : (d.factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf1
  calc (d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), (∏ i, u i) * (F u * F u)
      ≤ 1 * ∫ u in Set.Ici (0 : Fin d → ℝ), (∏ i, u i) * (F u * F u) :=
        mul_le_mul_of_nonneg_right hfi hnn
    _ ≤ ∫ u, B * |F u| := by rw [one_mul]; exact h1.trans h2
    _ = B * ∫ u, |F u| := integral_const_mul B _

end Distinct67.WPD.XuAux
end
end Src_Distinct67_WPD_Xu_Coef

section Src_Distinct67_WPD_Xu_Main

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPD

namespace XuAux

theorem re_mul_star_self (x : ℂ) : (x * star x).re = ‖x‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem cw_nonneg (w : BHB.Weight) (T : ℝ) (z : Zeta23.zetaZeroConfig.carrier) : 0 ≤ TMA.cw w.h T z :=
  mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)

theorem kap1_nonneg (w : BHB.Weight) : 0 ≤ w.kap1 := by
  show 0 ≤ ∫ x, w.h x
  exact integral_nonneg fun x => w.h_nonneg x

theorem momentLimit_of_condN (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) {c : ℝ}
    (hc : Tendsto (fun T => MM T (molCoef P θ T) (a T)) atTop (nhds c)) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (Xpoly (a T) z)).re) c := by
  intro ε hε
  have hk0 : 0 < |w.kap1| + 1 := by positivity
  have hball : ∀ᶠ T in atTop, |MM T (molCoef P θ T) (a T) - c| < ε / 2 / (|w.kap1| + 1) := by
    have := (Metric.tendsto_nhds.mp hc) (ε / 2 / (|w.kap1| + 1)) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [mixed_general_c hRH w P hP hθ hθ' hh hh' R M a ha (ε / 2) (half_pos hε), hball,
    eventually_ge_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hMM hT
  refine ⟨v.re, ?_, ?_⟩
  · refine (Complex.hasSum_re hv).congr_fun fun z => ?_
    rw [Complex.re_ofReal_mul]
  · have hD := dsc_nonneg_of_one_le hT
    set m := MM T (molCoef P θ T) (a T)
    have h1 : |v.re - w.kap1 * m * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      have := Complex.abs_re_le_norm (v - ((w.kap1 * m * TMA.Dsc T : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at this
      exact this.trans hb
    have h2 : |w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      have e : w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T = w.kap1 * (m - c) * TMA.Dsc T := by ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg hD]
      refine mul_le_mul_of_nonneg_right ?_ hD
      calc |w.kap1| * |m - c| ≤ (|w.kap1| + 1) * (ε / 2 / (|w.kap1| + 1)) :=
            mul_le_mul (by linarith) hMM.le (abs_nonneg _) hk0.le
        _ = ε / 2 := by field_simp
    have e : v.re - w.kap1 * c * TMA.Dsc T =
        (v.re - w.kap1 * m * TMA.Dsc T) + (w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T) := by ring
    show |v.re - w.kap1 * c * TMA.Dsc T| ≤ ε * TMA.Dsc T
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith

theorem integrableOn_mul_Dd {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) {MD : ℝ}
    (hMD : ∀ u ∈ Set.Icc (0 : Fin d → ℝ) (fun _ => 1), |Dd P θ d u| ≤ MD)
    (hF1 : ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    IntegrableOn (fun u => F u * Dd P θ d u) (Set.Ici 0) := by
  obtain ⟨CF, hCF⟩ := hF.bdd
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  refine integrableOn_Ici_of_bdd (C := CF * MD) (R := 1)
    (hF.meas.aestronglyMeasurable.mul ((Dd_continuousOn hP hθ d).aestronglyMeasurable measurableSet_Ici))
    (fun x hx => ?_) (fun x hx => hF1 x (left_ne_zero_of_mul hx))
  rw [abs_mul]
  exact mul_le_mul (hCF x) (hMD x ⟨fun i => (hx i).1, fun i => (hx i).2⟩) (abs_nonneg _) hCF0

theorem supp_unit {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) {h : ℝ} (hh : h ≤ 1)
    (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) : ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by
  intro u hu i
  obtain ⟨R, hR⟩ := hF.supp
  have h0 : ∀ j, 0 ≤ u j := fun j => (hR u hu j).1
  refine ⟨h0 i, ?_⟩
  have := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  linarith [hFh u hu]

theorem le_of_min {x ε a : ℝ} (ha : 0 ≤ a) (hx : x ≤ ε / (a + 1)) (hε : 0 ≤ ε) : a * x ≤ ε := by
  have h1 : a * x ≤ a * (ε / (a + 1)) := mul_le_mul_of_nonneg_left hx ha
  have h2 : a * (ε / (a + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end XuAux

theorem xu_mixed (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1) (d : ℕ) (hd : 1 ≤ d)
    (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) (hKψ : ∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (Xpoly (kernCoef d K T) z)).re)
      ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  intro ε hε
  obtain ⟨C, hC⟩ := hK.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set ψ' : ℝ := (ψ + 1) / 2 with hψ'def
  have hψψ' : ψ < ψ' := by rw [hψ'def]; linarith
  have hψ'1 : ψ' < 1 := by rw [hψ'def]; linarith
  have hψ'0 : 0 < ψ' := by linarith
  set κ := w.kap1 with hκ
  have hκ0 : 0 ≤ κ := XuAux.kap1_nonneg w

  obtain ⟨MD, hMD⟩ : ∃ MD : ℝ, ∀ u ∈ Set.Icc (0 : Fin (e + 1) → ℝ) (fun _ => 1), |Dd P θ (e + 1) u| ≤ MD := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin (e + 1) → ℝ)) (b := fun _ => 1)).exists_bound_of_continuousOn
      ((Dd_continuousOn hP hθ (e + 1)).mono Set.Icc_subset_Ici_self)
    exact ⟨M, fun u hu => by simpa [Real.norm_eq_abs] using hM u hu⟩
  have hMD0 : 0 ≤ MD := (abs_nonneg _).trans (hMD 0 ⟨le_rfl, fun _ => zero_le_one⟩)

  set G := Dgram P P θ
  set CA : ℝ := |κ * G| + 1 with hCA
  have hCA0 : 0 < CA := by positivity
  set η : ℝ := ε / (4 * CA) with hη
  have hη0 : 0 < η := by positivity
  have hηCA : η * CA = ε / 4 := by rw [hη]; field_simp
  set δ : ℝ := min (ε / 4 / (κ * MD + 1)) (ε * η / 2 / (κ * (2 * C) + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : κ * MD * δ ≤ ε / 4 :=
    XuAux.le_of_min (mul_nonneg hκ0 hMD0) (min_le_left _ _) (by positivity)
  have hδ2 : κ * (2 * C) * δ ≤ ε * η / 2 :=
    XuAux.le_of_min (mul_nonneg hκ0 (by positivity)) (min_le_right _ _) (by positivity)

  obtain ⟨K₁, hK₁, hK₁s, hK₁C, hK₁ψ, ⟨L, hL, hlip⟩, hint⟩ := XuAux.exists_approx hψψ' K hK hKs hKψ hC hδ0
  set K₂ : (Fin (e + 1) → ℝ) → ℝ := fun u => K u - K₁ u with hK₂def
  have hK₂ : FnRegular K₂ := by
    have e2 : K₂ = fun u => K u + -1 * K₁ u := funext fun u => by simp only [hK₂def]; ring
    rw [e2]
    exact hK.add (hK₁.const_mul (-1))
  have hK₂s : FnSymm K₂ := fun σ u => by
    show K (u ∘ σ) - K₁ (u ∘ σ) = K u - K₁ u
    rw [hKs σ u, hK₁s σ u]
  have hK₂ψ : ∀ u, K₂ u ≠ 0 → ∑ i, u i ≤ ψ' := by
    intro u hu
    by_cases h1 : K u = 0
    · have h2 : K₁ u ≠ 0 := fun h2 => hu (by simp only [hK₂def, h1, h2, sub_zero])
      exact hK₁ψ u h2
    · exact (hKψ u h1).trans hψψ'.le
  have hK₂C : ∀ u, |K₂ u| ≤ 2 * C := fun u => by
    have := abs_sub (K u) (K₁ u)
    have h1 := hC u
    have h2 := hK₁C u
    show |K u - K₁ u| ≤ 2 * C
    linarith
  have hKψ' : ∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ' := fun u hu => (hKψ u hu).trans hψψ'.le
  have hsplit : ∀ u, K u = K₁ u + K₂ u := fun u => by simp only [hK₂def]; ring

  have hreg₂ := Kern.regular_single (e + 1) hK₂ hK₂s
  have hker₂ := XuAux.hasKernel hK₂ hK₂s hK₂ψ
  have hmv := mean_value_b hRH w.toHeightWeight (XuAux.polyOf (e + 1) K₂ ψ') (XuAux.polyOf (e + 1) K₂ ψ')
    _ _ _ _ hker₂ hker₂ hreg₂ hreg₂ hψ'1 hψ'1
  have hPk : pairing (Kern.single (e + 1) K₂) (Kern.single (e + 1) K₂) ≤ 2 * C * δ :=
    (XuAux.pairing_single_le hK₂ hK₂s hK₂C (fun u hu => (hK₂ψ u hu).trans hψ'1.le)).trans
      (mul_le_mul_of_nonneg_left hint (by positivity))
  set Pk₂ := pairing (Kern.single (e + 1) K₂) (Kern.single (e + 1) K₂)

  have hgram := detector_gram hRH w P P hP hP hθ hθ'

  have hcond : ∀ᶠ T : ℝ in atTop, CondN ψ' (e + 1) (C + L) T (kernCoef (e + 1) K₁ T) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact XuAux.condN_of hK₁ hK₁s hψ'1 hK₁ψ hK₁C hL hlip hT
  have hpart1 := XuAux.momentLimit_of_condN hRH w P hP hθ hθ' hψ'0 hψ'1 (e + 1) (C + L)
    (fun T => kernCoef (e + 1) K₁ T) hcond (mm_mertens P hP hθ (e + 1) K₁ hK₁ hK₁s)

  set c := ((e + 1).factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K u * Dd P θ (e + 1) u with hc
  set c₁ := ((e + 1).factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₁ u * Dd P θ (e + 1) u
    with hc₁
  have hcc : |c - c₁| ≤ MD * δ := by
    have hI₁ := XuAux.integrableOn_mul_Dd hP hθ hK₁ hMD (XuAux.supp_unit hK₁ hψ'1.le hK₁ψ)
    have hI₂ := XuAux.integrableOn_mul_Dd hP hθ hK₂ hMD (XuAux.supp_unit hK₂ hψ'1.le hK₂ψ)
    have hsum : ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K u * Dd P θ (e + 1) u =
        (∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₁ u * Dd P θ (e + 1) u) +
          ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd P θ (e + 1) u := by
      rw [← integral_add hI₁ hI₂]
      congr 1
      funext u
      rw [hsplit u]
      ring
    have hdiff : c - c₁ = ((e + 1).factorial : ℝ)⁻¹ *
        ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd P θ (e + 1) u := by
      rw [hc, hc₁, hsum]
      ring
    have hK₂i : Integrable K₂ := XuAux.FnRegular.integrable hK₂
    have hpt : ∀ u, |K₂ u * Dd P θ (e + 1) u| ≤ MD * |K₂ u| := by
      intro u
      by_cases h0 : K₂ u = 0
      · rw [h0]; simp
      · have hu := XuAux.supp_unit hK₂ hψ'1.le hK₂ψ u h0
        rw [abs_mul, mul_comm MD]
        exact mul_le_mul_of_nonneg_left (hMD u ⟨fun i => (hu i).1, fun i => (hu i).2⟩) (abs_nonneg _)
    have hbound : |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd P θ (e + 1) u| ≤ MD * δ := by
      calc |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd P θ (e + 1) u|
          ≤ ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), |K₂ u * Dd P θ (e + 1) u| := by
            have := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ici (0 : Fin (e + 1) → ℝ)))
              (fun u => K₂ u * Dd P θ (e + 1) u)
            simpa only [Real.norm_eq_abs] using this
        _ ≤ ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), MD * |K₂ u| :=
            setIntegral_mono_on hI₂.abs (hK₂i.abs.const_mul MD).integrableOn measurableSet_Ici
              fun u _ => hpt u
        _ ≤ ∫ u, MD * |K₂ u| :=
            setIntegral_le_integral (hK₂i.abs.const_mul MD)
              (Eventually.of_forall fun u => mul_nonneg hMD0 (abs_nonneg _))
        _ = MD * ∫ u, |K₂ u| := integral_const_mul MD _
        _ ≤ MD * δ := mul_le_mul_of_nonneg_left hint hMD0
    have hf : (0 : ℝ) < (e + 1).factorial := by exact_mod_cast Nat.factorial_pos (e + 1)
    have hf1 : ((e + 1).factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (e + 1))
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hf)]
    calc ((e + 1).factorial : ℝ)⁻¹ * |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * Dd P θ (e + 1) u|
        ≤ 1 * (MD * δ) := mul_le_mul hf1 hbound (abs_nonneg _) zero_le_one
      _ = MD * δ := one_mul _

  filter_upwards [hpart1 (ε / 4) (by positivity), hgram 1 one_pos, hmv (ε * η / 2) (by positivity),
    eventually_gt_atTop (1 : ℝ)] with T ⟨v₁, hv₁, hb₁⟩ ⟨a, ha, hba⟩ ⟨b, hb, hbb⟩ hT
  have hD : 0 ≤ TMA.Dsc T := dsc_nonneg_of_one_le hT.le
  have ha' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * ‖detector P θ T z‖ ^ 2) a :=
    ha.congr_fun fun z => by rw [XuAux.re_mul_star_self]
  have hb' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * ‖Xpoly (kernCoef (e + 1) K₂ T) z‖ ^ 2) b :=
    hb.congr_fun fun z => by rw [XuAux.re_mul_star_self, XuAux.eval_eq_Xpoly hK₂ψ hT]
  obtain ⟨v₂, hv₂, hv₂b⟩ := D9.cross_amgm (wt := fun z => TMA.cw w.h T z) (f := fun z => detector P θ T z)
    (g := fun z => Xpoly (kernCoef (e + 1) K₂ T) z) (fun z => XuAux.cw_nonneg w T z) hη0 ha' hb'
  refine ⟨v₁ + v₂, ?_, ?_⟩
  · refine (hv₁.add hv₂).congr_fun fun z => ?_
    rw [XuAux.Xpoly_add hsplit hK₁ψ hK₂ψ hT]
    simp only [starRingEnd_apply, star_add, mul_add, Complex.add_re]
  ·
    have haU : a ≤ CA * TMA.Dsc T := by
      have h1 := (abs_le.mp hba).2
      have h2 : κ * G * TMA.Dsc T ≤ |κ * G| * TMA.Dsc T :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hD
      rw [hCA]
      linarith
    have hbU : b ≤ ε * η * TMA.Dsc T := by
      have h1 := (abs_le.mp hbb).2
      have h2 : κ * Pk₂ * TMA.Dsc T ≤ κ * (2 * C * δ) * TMA.Dsc T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPk hκ0) hD
      have h3 : κ * (2 * C * δ) * TMA.Dsc T ≤ ε * η / 2 * TMA.Dsc T := by
        refine mul_le_mul_of_nonneg_right ?_ hD
        have : κ * (2 * C * δ) = κ * (2 * C) * δ := by ring
        rw [this]
        exact hδ2
      linarith
    have hv₂U : |v₂| ≤ ε / 2 * TMA.Dsc T := by
      have h1 : η * a ≤ ε / 4 * TMA.Dsc T := by
        have := mul_le_mul_of_nonneg_left haU hη0.le
        rw [← mul_assoc, hηCA] at this
        exact this
      have h2 : b / (4 * η) ≤ ε / 4 * TMA.Dsc T := by
        rw [div_le_iff₀ (by positivity)]
        have : ε / 4 * TMA.Dsc T * (4 * η) = ε * η * TMA.Dsc T := by ring
        rw [this]
        exact hbU
      linarith
    have hcU : |κ * (c₁ - c) * TMA.Dsc T| ≤ ε / 4 * TMA.Dsc T := by
      rw [abs_mul, abs_mul, abs_of_nonneg hκ0, abs_of_nonneg hD, abs_sub_comm]
      refine mul_le_mul_of_nonneg_right ?_ hD
      calc κ * |c - c₁| ≤ κ * (MD * δ) := mul_le_mul_of_nonneg_left hcc hκ0
        _ = κ * MD * δ := by ring
        _ ≤ ε / 4 := hδ1
    have e1 : v₁ + v₂ - w.kap1 * c * TMA.Dsc T =
        (v₁ - w.kap1 * c₁ * TMA.Dsc T) + v₂ + κ * (c₁ - c) * TMA.Dsc T := by
      rw [hκ]; ring
    show |v₁ + v₂ - w.kap1 * c * TMA.Dsc T| ≤ ε * TMA.Dsc T
    rw [e1]
    have := abs_add_le ((v₁ - w.kap1 * c₁ * TMA.Dsc T) + v₂) (κ * (c₁ - c) * TMA.Dsc T)
    have := abs_add_le (v₁ - w.kap1 * c₁ * TMA.Dsc T) v₂
    have hb₁' : |v₁ - w.kap1 * c₁ * TMA.Dsc T| ≤ ε / 4 * TMA.Dsc T := hb₁
    linarith

end Distinct67.WPD
end
end Src_Distinct67_WPD_Xu_Main

section Src_Distinct67_WPD_Delta_Coef

open Filter
open scoped BigOperators

noncomputable section

namespace Distinct67.WPD.DeltaAux

open Distinct67

theorem sort_getD (s : Finset ℕ) {k : ℕ} (h : s.card = k) (i : Fin k) :
    (s.sort (· ≤ ·)).getD i 0 = s.orderEmbOfFin h i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Finset.length_sort, h]; exact i.2),
    Option.getD_some, Finset.orderEmbOfFin_apply]
  rfl

theorem image_orderEmbOfFin (s : Finset ℕ) {k : ℕ} (h : s.card = k) :
    Finset.univ.image (s.orderEmbOfFin h) = s := by
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]

theorem exists_tuple {n d : ℕ} (hsq : Squarefree n) (hc : n.primeFactors.card = d) :
    ∃ p : Fin d → ℕ, StrictMono p ∧ (∀ i, (p i).Prime) ∧ ∏ i, p i = n := by
  refine ⟨n.primeFactors.orderEmbOfFin hc, (n.primeFactors.orderEmbOfFin hc).strictMono,
    fun i => Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem _ hc i), ?_⟩
  rw [WPB.MB.prod_eq_prod_image (n.primeFactors.orderEmbOfFin hc).injective, image_orderEmbOfFin,
    Nat.prod_primeFactors_of_squarefree hsq]

theorem kernCoef_tuple {r : ℕ} (K : (Fin r → ℝ) → ℝ) (T : ℝ) {p : Fin r → ℕ} (hp : StrictMono p)
    (hpr : ∀ i, (p i).Prime) :
    kernCoef r K T (∏ i, p i) = (∏ i, un T (p i)) * K (fun i => un T (p i)) := by
  have hsq := WPB.MB.squarefree_prod_tuple hp.injective hpr
  have hc := WPB.MB.card_primeFactors_prod_tuple hp.injective hpr
  have hpf := WPB.MB.primeFactors_prod_tuple hp.injective hpr
  have hfs : ∀ x, p x ∈ (∏ i, p i).primeFactors := fun x => by
    rw [hpf]; exact Finset.mem_image_of_mem p (Finset.mem_univ x)
  have hu := Finset.orderEmbOfFin_unique hc hfs hp
  have harg : (fun i : Fin r => un T (((∏ i, p i).primeFactors.sort (· ≤ ·)).getD i 0)) =
      fun i => un T (p i) := by
    funext i
    rw [sort_getD _ hc i, ← hu]
  have hprod : ∏ q ∈ (∏ i, p i).primeFactors, un T q = ∏ i, un T (p i) := by
    rw [hpf, Finset.prod_image (fun i _ j _ h => hp.injective h)]
  unfold kernCoef
  rw [if_pos ⟨hsq, hc⟩, harg, hprod]

theorem kernCoef_tuple_ne {d r : ℕ} (hdr : d ≠ r) (K : (Fin d → ℝ) → ℝ) (T : ℝ) {p : Fin r → ℕ}
    (hp : StrictMono p) (hpr : ∀ i, (p i).Prime) : kernCoef d K T (∏ i, p i) = 0 := by
  unfold kernCoef
  rw [if_neg]
  rintro ⟨-, hc⟩
  rw [WPB.MB.card_primeFactors_prod_tuple hp.injective hpr] at hc
  exact hdr hc.symm

theorem card_of_kernCoef_ne_zero {d : ℕ} {K : (Fin d → ℝ) → ℝ} {T : ℝ} {n : ℕ} (h : kernCoef d K T n ≠ 0) :
    Squarefree n ∧ n.primeFactors.card = d := by
  unfold kernCoef at h
  split_ifs at h with hn
  · exact hn
  · exact absurd rfl h

theorem kernCoef_ne_zero {d : ℕ} {K : (Fin d → ℝ) → ℝ} {T : ℝ} {n : ℕ} (h : kernCoef d K T n ≠ 0) :
    ∃ p : Fin d → ℕ, StrictMono p ∧ (∀ i, (p i).Prime) ∧ ∏ i, p i = n ∧ K (fun i => un T (p i)) ≠ 0 := by
  obtain ⟨hsq, hc⟩ := card_of_kernCoef_ne_zero h
  obtain ⟨p, hp, hpr, hprod⟩ := exists_tuple hsq hc
  refine ⟨p, hp, hpr, hprod, fun hK => h ?_⟩
  rw [← hprod, kernCoef_tuple K T hp hpr, hK, mul_zero]

theorem abs_kernCoef_le {d : ℕ} {K : (Fin d → ℝ) → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, |K u| ≤ B) {T : ℝ}
    (hT : 1 < T) (n : ℕ) : |kernCoef d K T n| ≤ B * ∏ p ∈ n.primeFactors, un T p := by
  have hP : 0 ≤ ∏ p ∈ n.primeFactors, un T p := Finset.prod_nonneg fun p _ => WPB.WE.un_nonneg hT p
  unfold kernCoef
  split_ifs
  · rw [abs_mul, abs_of_nonneg hP, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _) hP
  · simpa using mul_nonneg hB0 hP

theorem kernCoef_supp {d : ℕ} {K : (Fin d → ℝ) → ℝ} {h : ℝ} (hK : ∀ u, K u ≠ 0 → ∑ i, u i ≤ h) {T : ℝ}
    (hT : 1 < T) {n : ℕ} (hn : kernCoef d K T n ≠ 0) : 1 ≤ n ∧ n ≤ ⌊T ^ h⌋₊ := by
  obtain ⟨p, hp, hpr, rfl, hKp⟩ := kernCoef_ne_zero hn
  have hpos := WPB.MB.prod_tuple_pos hpr
  refine ⟨hpos, Nat.le_floor ?_⟩
  have hs := hK _ hKp
  rw [WPB.WK.sum_un T p hpr] at hs
  have hlogT := Real.log_pos hT
  have hT0 : 0 < T := by linarith
  have hn0 : (0 : ℝ) < ((∏ i, p i : ℕ) : ℝ) := by exact_mod_cast hpos
  rw [div_le_iff₀ hlogT] at hs
  calc ((∏ i, p i : ℕ) : ℝ) = Real.exp (Real.log ((∏ i, p i : ℕ) : ℝ)) := (Real.exp_log hn0).symm
    _ ≤ Real.exp (h * Real.log T) := Real.exp_le_exp.mpr hs
    _ = T ^ h := by rw [Real.rpow_def_of_pos hT0, mul_comm]

def csharp (ψ : ℝ) (A : Word) (T : ℝ) (n : ℕ) : ℝ :=
  WPB.wordAF ψ T A n -
    ∑ r ∈ Finset.range (WPB.wordDeg A + 1), kernCoef r ((A.kern.dilate ψ).f r) T n

def sharpPoly (ψ : ℝ) (A : Word) : DPoly := ⟨csharp ψ A, ψ * A.len⟩

theorem sharp_hasKernel {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (A : Word) (hA : A.Regular) (hl : A.len ≤ 1) :
    (sharpPoly ψ A).HasKernel 0 (WPB.wordDeg A) where
  deg := fun _ _ _ => rfl
  klen := fun _ _ h => absurd rfl h
  k1 := by
    intro T n hn
    change csharp ψ A T n ≠ 0 at hn
    unfold csharp at hn
    by_cases hw : WPB.wordAF ψ T A n = 0
    · rw [hw, zero_sub, neg_ne_zero] at hn
      obtain ⟨r, hr, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      rw [(card_of_kernCoef_ne_zero hk).2]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    · exact WPB.wordAF_primeFactors ψ T A n hw
  k2 := by
    obtain ⟨C, hC⟩ := WPB.wordAF_bound ψ hψ hψ1 A hA hl
    have hreg := WPB.word_kern_dilate_regular ψ hψ A hA
    choose B hB using fun r => (hreg.reg r).bdd
    refine ⟨C + ∑ r ∈ Finset.range (WPB.wordDeg A + 1), |B r|, fun T hT n => ?_⟩
    change |csharp ψ A T n| ≤ _
    unfold csharp
    calc |WPB.wordAF ψ T A n - ∑ r ∈ Finset.range (WPB.wordDeg A + 1), kernCoef r ((A.kern.dilate ψ).f r) T n|
        ≤ |WPB.wordAF ψ T A n| +
            ∑ r ∈ Finset.range (WPB.wordDeg A + 1), |kernCoef r ((A.kern.dilate ψ).f r) T n| :=
          (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ C * ∏ p ∈ n.primeFactors, un T p +
            ∑ r ∈ Finset.range (WPB.wordDeg A + 1), |B r| * ∏ p ∈ n.primeFactors, un T p :=
          add_le_add (hC T hT n) (Finset.sum_le_sum fun r _ =>
            abs_kernCoef_le (abs_nonneg _) (fun u => (hB r u).trans (le_abs_self _)) hT n)
      _ = _ := by rw [← Finset.sum_mul, add_mul]
  k3 := by
    intro T hT r p hp hpr
    change csharp ψ A T (∏ i, p i) = (∏ i, un T (p i)) * (0 : Kern).f r _
    rw [Kern.zero_f, mul_zero]
    unfold csharp
    rw [WPB.wordAF_k3 ψ hψ A hA T hT r p hp hpr]
    by_cases hr : r ≤ WPB.wordDeg A
    · rw [Finset.sum_eq_single r]
      · rw [kernCoef_tuple _ T hp hpr, sub_self]
      · intro b _ hb
        exact kernCoef_tuple_ne hb _ T hp hpr
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · have h0 : (A.kern.dilate ψ).f r (fun i => un T (p i)) = 0 := WPB.word_kern_deg ψ A r (by omega) _
      rw [h0, mul_zero, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun b hb =>
        kernCoef_tuple_ne (by have := Finset.mem_range.mp hb; omega) _ T hp hpr

theorem eval_decomp {ψ T : ℝ} (hT : 1 < T) (hψ : 0 < ψ) (A : Word) (hA : A.Regular) (z : ℂ) :
    A.eval ψ T z = ∑ r ∈ Finset.range (WPB.wordDeg A + 1), Xpoly (kernCoef r ((A.kern.dilate ψ).f r) T) z +
      (sharpPoly ψ A).eval T z := by
  rw [WPB.word_eval_eq ψ T hT A z]
  have hX : ∀ r, Xpoly (kernCoef r ((A.kern.dilate ψ).f r) T) z =
      ∑ n ∈ Finset.Icc 1 ⌊T ^ (ψ * A.len)⌋₊,
        ((kernCoef r ((A.kern.dilate ψ).f r) T n : ℝ) : ℂ) * (n : ℂ) ^ (-z) := by
    intro r
    unfold Xpoly
    refine tsum_eq_sum fun n hn => ?_
    by_cases h : kernCoef r ((A.kern.dilate ψ).f r) T n = 0
    · simp [h]
    · exact absurd (Finset.mem_Icc.mpr
        (kernCoef_supp (fun u hu => WPB.word_kern_lenLE ψ hψ A hA r u hu) hT h)) hn
  simp only [hX, DPoly.eval, sharpPoly, csharp]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_mul]
  push_cast
  ring

end Distinct67.WPD.DeltaAux
end
end Src_Distinct67_WPD_Delta_Coef

section Src_Distinct67_WPD_Delta_Moments

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPD.DeltaAux

open Distinct67

theorem momentLimit_congr_ev {w : TMA.HeightWeight} {f g : ℝ → ℂ → ℝ} {c : ℝ}
    (h : ∀ᶠ T : ℝ in atTop, ∀ z, f T z = g T z) (hf : MomentLimit w f c) : MomentLimit w g c := by
  intro ε hε
  filter_upwards [hf ε hε, h] with T ⟨v, hv, hb⟩ hT
  exact ⟨v, by simpa only [hT] using hv, hb⟩

theorem re_mul_star_self (x : ℂ) : (x * star x).re = ‖x‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem cross_zero (w : TMA.HeightWeight) {f g : ℝ → ℂ → ℂ} {G : ℝ}
    (hf : MomentLimit w (fun T z => (f T z * star (f T z)).re) G)
    (hg : MomentLimit w (fun T z => (g T z * star (g T z)).re) 0) :
    MomentLimit w (fun T z => (f T z * star (g T z)).re) 0 := by
  intro ε hε
  set M := |w.kap1 * G| + 1 with hM
  have hM0 : 0 < M := by positivity
  set η := ε / (2 * M) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [hf 1 one_pos, hg (2 * ε * η) (by positivity), eventually_ge_atTop (1 : ℝ)]
    with T ⟨A, hA, hAb⟩ ⟨B, hB, hBb⟩ hT
  have hA' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * ‖f T z‖ ^ 2) A := by
    simpa only [re_mul_star_self] using hA
  have hB' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * ‖g T z‖ ^ 2) B := by
    simpa only [re_mul_star_self] using hB
  have hwt : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  obtain ⟨v, hv, hvb⟩ := D9.cross_amgm (wt := fun z => TMA.cw w.h T z) (f := fun z => f T z)
    (g := fun z => g T z) hwt hη0 hA' hB'
  refine ⟨v, hv, ?_⟩
  have hD := dsc_nonneg_of_one_le hT
  rw [mul_zero, zero_mul, sub_zero]
  have hA2 : A ≤ M * TMA.Dsc T := by
    have h1 := (abs_le.mp hAb).2
    have h2 : w.kap1 * G * TMA.Dsc T ≤ |w.kap1 * G| * TMA.Dsc T :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hD
    rw [hM]
    linarith
  have hB2 : B ≤ 2 * ε * η * TMA.Dsc T := by
    have h1 := (abs_le.mp hBb).2
    simp only [mul_zero, zero_mul, sub_zero] at h1
    exact h1
  calc |v| ≤ η * A + B / (4 * η) := hvb
    _ ≤ η * (M * TMA.Dsc T) + 2 * ε * η * TMA.Dsc T / (4 * η) := by gcongr
    _ = ε * TMA.Dsc T := by
        rw [hη]
        field_simp
        ring

theorem limit_of_mixed (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) {L : ℝ}
    (hL : Tendsto (fun T => MM T (molCoef P θ T) (a T)) atTop (nhds L)) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (Xpoly (a T) z)).re) L := by
  intro ε hε
  have hk : 0 < |w.kap1| + 1 := by positivity
  filter_upwards [mixed_general_c hRH w P hP hθ hθ' hh hh' R M a ha (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hL (ε / 2 / (|w.kap1| + 1)) (by positivity), eventually_ge_atTop (1 : ℝ)]
    with T ⟨v, hv, hvb⟩ hT1 hT
  refine ⟨v.re, ?_, ?_⟩
  · simpa only [Complex.re_ofReal_mul] using Complex.hasSum_re hv
  · have hD := dsc_nonneg_of_one_le hT
    set X := MM T (molCoef P θ T) (a T) with hX
    have h1 : |v.re - w.kap1 * X * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      have := Complex.abs_re_le_norm (v - ((w.kap1 * X * TMA.Dsc T : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at this
      exact this.trans hvb
    have hXL : |X - L| ≤ ε / 2 / (|w.kap1| + 1) := by
      rw [Real.dist_eq] at hT1
      exact hT1.le
    have h2 : |w.kap1 * X * TMA.Dsc T - w.kap1 * L * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      rw [show w.kap1 * X * TMA.Dsc T - w.kap1 * L * TMA.Dsc T = w.kap1 * (X - L) * TMA.Dsc T by ring,
        abs_mul, abs_mul, abs_of_nonneg hD]
      apply mul_le_mul_of_nonneg_right _ hD
      calc |w.kap1| * |X - L| ≤ (|w.kap1| + 1) * (ε / 2 / (|w.kap1| + 1)) :=
            mul_le_mul (by linarith) hXL (abs_nonneg _) hk.le
        _ = ε / 2 := by field_simp
    calc |v.re - w.kap1 * L * TMA.Dsc T|
        = |(v.re - w.kap1 * X * TMA.Dsc T) + (w.kap1 * X * TMA.Dsc T - w.kap1 * L * TMA.Dsc T)| := by
          ring_nf
      _ ≤ |v.re - w.kap1 * X * TMA.Dsc T| + |w.kap1 * X * TMA.Dsc T - w.kap1 * L * TMA.Dsc T| :=
          abs_add_le _ _
      _ ≤ ε / 2 * TMA.Dsc T + ε / 2 * TMA.Dsc T := add_le_add h1 h2
      _ = ε * TMA.Dsc T := by ring

theorem kernCoef_zero_eq (K : (Fin 0 → ℝ) → ℝ) (T : ℝ) (n : ℕ) :
    kernCoef 0 K T n = if n = 1 then K 0 else 0 := by
  unfold kernCoef
  by_cases hn : n = 1
  · subst hn
    rw [if_pos ⟨squarefree_one, by simp⟩, if_pos rfl]
    simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul]
    congr 1
    funext i
    exact i.elim0
  · rw [if_neg hn, if_neg]
    rintro ⟨hsq, hc⟩
    rcases Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hc) with h0 | h1
    · exact not_squarefree_zero (h0 ▸ hsq)
    · exact hn h1

theorem condN_const (K : (Fin 0 → ℝ) → ℝ) {h : ℝ} (hh : 0 < h) {T : ℝ} (hT : 1 < T) :
    CondN h 0 |K 0| T (kernCoef 0 K T) where
  supp := by
    intro n hn
    rw [kernCoef_zero_eq] at hn
    split_ifs at hn with h1
    · subst h1
      refine ⟨le_rfl, ?_, by simp⟩
      simpa using Real.one_le_rpow hT.le hh.le
    · exact absurd rfl hn
  bdd := by
    intro n
    have hP : 0 ≤ ∏ p ∈ n.primeFactors, un T p := Finset.prod_nonneg fun p _ => WPB.WE.un_nonneg hT p
    rw [kernCoef_zero_eq]
    split_ifs with h1
    · subst h1
      simp
    · simpa using mul_nonneg (abs_nonneg (K 0)) hP
  bv := by
    intro m hm
    refine ⟨fun _ => 0, fun t _ => by simp, ?_, fun p hp _ => ?_⟩
    · rw [eVariationOn.constant_on (by simp [Set.Subsingleton])]
      exact zero_le
    · rw [kernCoef_zero_eq, if_neg, mul_zero]
      intro h1
      have := Nat.eq_one_of_mul_eq_one_right h1
      exact hp.one_lt.ne' this

theorem const_limit (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (K : (Fin 0 → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (Xpoly (kernCoef 0 K T) z)).re)
      (((0 : ℕ).factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin 0 → ℝ), K u * Dd P θ 0 u) := by
  refine limit_of_mixed hRH w P hP hθ hθ' (h := 1 / 2) (by norm_num) (by norm_num) 0 |K 0|
    (fun T => kernCoef 0 K T) ?_ (mm_mertens P hP hθ 0 K hK hKs)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact condN_const K (by norm_num) hT

end Distinct67.WPD.DeltaAux
end
end Src_Distinct67_WPD_Delta_Moments
