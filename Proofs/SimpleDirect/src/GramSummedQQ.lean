/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramSummedBoundary

open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram
open BHB.MTP

def freshPrimes (y : ℝ) (n : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 ⌊y/n⌋₊).filter Nat.Prime).filter (fun p => ¬p ∣ n)

def freshAvg (y L : ℝ) (r n : ℕ) (H : ℕ → ℝ) : ℝ :=
  ∑ p ∈ freshPrimes y n, (Real.log p/L)^(r+1)/(p:ℝ)*H (n*p)

def localVar (n : ℕ) : ℝ := (n:ℝ)/Nat.totient n * (1+varpi n)

theorem localVar_nonneg (n : ℕ) : 0 ≤ localVar n := mul_nonneg
  (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith [MV.varpi_nonneg n])

theorem localVar_fresh {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hpn : ¬ p ∣ n) :
    localVar (n*p) ≤ 4*localVar n := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ)<p := by linarith
  have hpr : (p:ℝ)/((p:ℝ)-1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hl : Real.log p/((p:ℝ)-1) ≤ 1 :=
    (div_le_one (by linarith)).mpr (Real.log_le_sub_one_of_pos hp0)
  have hnϕ : 0 ≤ (n:ℝ)/Nat.totient n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hv := MV.varpi_nonneg n
  have hc : 0 ≤ 1 + (varpi n + Real.log p / ((p:ℝ)-1)) := by
    have hlog := div_nonneg (Real.log_natCast_nonneg p) (sub_nonneg.mpr hp1.le)
    linarith
  unfold localVar
  rw [BHB.MT.div_totient_mul_prime hn hp hpn, MV.varpi_mul_prime hn hp hpn]
  calc _ ≤ ((n:ℝ)/Nat.totient n*2)*(2*(1+varpi n)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpr hnϕ) (by linarith) hc (by positivity)
       _ = _ := by ring

theorem prime_box_mass :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {y L : ℝ} (n r : ℕ), 1 ≤ n → (n:ℝ) ≤ y →
      1 ≤ Real.log y → Real.log y ≤ L →
      (∑ p ∈ freshPrimes y n, (Real.log p/L)^(r+1)/(p:ℝ)) ≤ C := by
  obtain ⟨C,hC,hm⟩ := prime_mark_mass
  refine ⟨1+C,by positivity,?_⟩
  intro y L n r hn hny hl hL
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hy0 : 0<y := hn0.trans_le hny
  have hL0 : 0<L := by linarith
  have hX := (one_le_div hn0).mpr hny
  have hXL := (Real.log_le_log (div_pos hy0 hn0) (div_le_self hy0.le hn1)).trans hL
  calc _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊y/n⌋₊).filter Nat.Prime, (Real.log p/L)^(r+1)/(p:ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
              div_nonneg (pow_nonneg (div_nonneg (Real.log_natCast_nonneg p) hL0.le) _) (Nat.cast_nonneg p)
       _ ≤ (Real.log (y/n)+C)/L := hm hX hL0 hXL r
       _ ≤ _ := by
         rw [div_le_iff₀ hL0]
         have hc := mul_le_mul_of_nonneg_left (hl.trans hL) hC
         linarith

/-- The full QQn remainder, including varpi(nP), after one free mark.
The constants are uniform over all n≤y and the Cauchy radii, and the
right side is dominated by the published BHB outer error envelope. -/
theorem summed_errQ :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {y L ρ : ℝ} (n r : ℕ), 1 ≤ n → (n:ℝ) ≤ y →
      1 ≤ Real.log y → Real.log y ≤ L → 0 ≤ ρ →
      freshAvg y L r n (errQ y ρ) ≤ K *
        (BHB.mobiusF (1/32) n/(Real.log y)^2 + localVar n*ρ/Real.log y) := by
  obtain ⟨M,hM,he⟩ := summed_errA
  obtain ⟨C,hC,hc⟩ := prime_box_mass
  refine ⟨M+4*C,by positivity,?_⟩
  intro y L ρ n r hn hny hl hL hρ
  let F := BHB.mobiusF (1/32) n
  let l := Real.log y
  let a := fun p : ℕ => (Real.log p/L)^(r+1)/(p:ℝ)
  have hl0 : 0<l := by dsimp [l]; linarith
  have hL0 : 0<L := hl0.trans_le hL
  have hF : 0 ≤ F := (BHB.mobiusF_pos (by norm_num : (1/32:ℝ)<1) n).le
  have hv := localVar_nonneg n
  have ha (p : ℕ) : 0 ≤ a p :=
    div_nonneg (pow_nonneg (div_nonneg (Real.log_natCast_nonneg p) hL0.le) _) (Nat.cast_nonneg p)
  have hpoint (p : ℕ) (hp : p ∈ freshPrimes y n) :
      a p * errQ y ρ (n*p) ≤
        a p*errA y (n*p) + a p*(4*localVar n*ρ/l) := by
    obtain ⟨hp',hpn⟩ := Finset.mem_filter.mp hp
    have hub := localVar_fresh hn (Finset.mem_filter.mp hp').2 hpn
    unfold errQ
    change a p*(errA y (n*p) + localVar (n*p)*ρ/l) ≤ _
    rw [mul_add]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hub hρ) hl0.le) (ha p))
  have hcoef : 0 ≤ 4*localVar n*ρ/l := by positivity
  calc _ ≤ ∑ p ∈ freshPrimes y n, (a p*errA y (n*p) + a p*(4*localVar n*ρ/l)) :=
            Finset.sum_le_sum hpoint
       _ ≤ M*F/l^2 + C*(4*localVar n*ρ/l) := by
            rw [Finset.sum_add_distrib,← Finset.sum_mul]
            exact add_le_add (he n r hn hny hl hL)
              (mul_le_mul_of_nonneg_right (hc n r hn hny hl hL) hcoef)
       _ ≤ _ := by
            have h₁ := mul_nonneg (by positivity : 0 ≤ 4*C) (div_nonneg hF (sq_nonneg l))
            have h₂ := mul_nonneg hM (div_nonneg (mul_nonneg hv hρ) hl0.le)
            change _ ≤ (M+4*C)*(F/l^2 + localVar n*ρ/l)
            calc
              _ ≤ M*F/l^2 + C*(4*localVar n*ρ/l)
                    + (4*C*(F/l^2) + M*(localVar n*ρ/l)) :=
                le_add_of_nonneg_right (add_nonneg h₁ h₂)
              _ = _ := by ring
end FortyBoxGram
end
