/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMarkedCoprimeAsymptotic

open scoped BigOperators ArithmeticFunction Nat Real
open Complex BHB.MTP
noncomputable section
namespace FortyBoxGram
open FortyBoxMarked Physical

def profileMass (y : ℝ) (n : ℕ) := ((n:ℝ)/φ n)/Real.log y

theorem fresh_profile_mass : ∃ D : ℝ, 0≤D ∧ ∀ {y L : ℝ} (r n : ℕ), 0 < n → (n:ℝ)≤y →
    1≤Real.log y → Real.log y≤L → freshAvg y L r n (profileMass y) ≤ D*profileMass y n := by
  obtain ⟨C,hC,h⟩ := prime_box_mass
  refine ⟨2*C,by positivity,?_⟩
  intro y L r n hn hny hy hL
  have hl0 : 0 < Real.log y := by linarith
  have hL0 : 0 < L := by linarith
  let a := fun p : ℕ => (Real.log p/L)^(r+1)/(p:ℝ)
  have ha (p : ℕ) : 0≤a p := div_nonneg
    (pow_nonneg (div_nonneg (Real.log_natCast_nonneg p) hL0.le) _) (Nat.cast_nonneg _)
  have hrat : 0≤(n:ℝ)/φ n := by positivity
  have hM : 0≤profileMass y n := div_nonneg hrat hl0.le
  have hpoint (p : ℕ) (hp : p ∈ freshPrimes y n) : profileMass y (n*p) ≤ 2*profileMass y n := by
    obtain ⟨hbox,hpn⟩ := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hbox).2
    have hp2 : (2:ℝ)≤p := by exact_mod_cast hpr.two_le
    have hdiv : (p:ℝ)/((p:ℝ)-1)≤2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    unfold profileMass
    rw [BHB.MT.div_totient_mul_prime hn hpr hpn]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hrat) hl0.le).trans_eq (by ring)
  calc _ ≤ ∑ p ∈ freshPrimes y n, a p*(2*profileMass y n) :=
           Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hpoint p hp) (ha p)
       _ ≤ C*(2*profileMass y n) := by
            rw [←Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (h n r hn hny hy hL) (mul_nonneg (by norm_num) hM)
       _ = _ := by ring

theorem markProfile_zero (l : Label) (y L : ℝ) (z : ℕ → ℂ) :
    markProfile l y L z (fun _ => 0) = fun _ => 0 := by
  have hz (r : ℕ) : heightMark y L r z (fun _ => 0) = fun _ => 0 := by
    funext n; simp [heightMark]
  cases l with
  | empty => rfl
  | one r => exact hz r
  | two r s => simp [markProfile,hz]

theorem physical_profile_sizes (j : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {y L ρ : ℝ}, 1≤Real.log y → Real.log y≤L → 0 < ρ → ρ*Real.log y≤1/100 →
      ∀ (e α ν β w : ℂ), ‖e‖≤6*ρ → ‖α‖≤ρ → ‖ν‖≤ρ → ‖β‖≤ρ → ‖w‖≤ρ →
      ∀ (l : Label) (n : ℕ), 0 < n → (n:ℝ)≤y →
      ‖markProfile l y L (phaseCoeff (aWeight (e+w))) (baseA j y (e+w)) n‖ ≤ C*profileMass y n ∧
      ‖markProfile l y L (phaseCoeff (qWeight (taup e α ν β w))) (baseQ j y e α ν β w) n‖
        ≤ C*profileMass y n := by
  obtain ⟨D,hD,hd⟩ := fresh_profile_mass
  obtain ⟨B,hB,hb⟩ := physical_phase_bound
  let K := 3*monoNorm j
  have hN : 0 ≤ monoNorm j := sq_nonneg _
  have hK : 0≤K := mul_nonneg (by norm_num) hN
  refine ⟨K*((1+B*D)^2+(1+B*D)),by positivity,?_⟩
  intro y L ρ hy hL hρ hρl e α ν β w he hα hν hβ hw l n hn hny
  have hl0 : 0 < Real.log y := by linarith
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 < y := hnR.trans_le hny
  have hlam : ‖e+w‖*Real.log y≤1 := by
    calc _ ≤ (7*ρ)*Real.log y := mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) hl0.le
         _ ≤ _ := by linarith only [hρl]
  have hs (m : ℕ) (hm : 0 < m) (hmy : (m:ℝ)≤y) :
    ‖baseA j y (e+w) m‖ ≤ K*profileMass y m ∧
    ‖baseQ j y e α ν β w m‖ ≤ K*profileMass y m := by
    have hmR : (0:ℝ) < m := by exact_mod_cast hm
    have hrat : 0≤(m:ℝ)/φ m := by positivity
    have hV : Real.log (y/m) ∈ Set.Icc 0 (Real.log y) :=
      ⟨Real.log_nonneg ((one_le_div hmR).mpr hmy),
       Real.log_le_log (div_pos hy0 hmR) (div_le_self hy0.le (by exact_mod_cast hm))⟩
    have hA := Distinct67.WPC.BHB.MTP.norm_AAm_le (Distinct67.WPC.monoTap j) hy hlam hV
    have hQ := Distinct67.WPC.BHB.MTP.norm_QQm_le (Distinct67.WPC.monoTap j) hy hρ hρl
      he hα hν hβ hw hV
    have aux (b : ℂ) (hb : ‖b‖≤3/Real.log y) :
        ‖(monoNorm j:ℂ)*((((m:ℝ)/φ m:ℝ):ℂ)*b)‖ ≤ K*profileMass y m := by
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hN,
        Complex.norm_real,Real.norm_of_nonneg hrat]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hrat) hN).trans_eq
        (by dsimp [K,profileMass]; ring)
    exact ⟨aux _ hA,aux _ (hQ.trans (div_le_div_of_nonneg_right (by norm_num) hl0.le))⟩
  have hsize (m : ℕ) (_ : 0 < m) (_ : (m:ℝ)≤y) : 0≤profileMass y m :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hl0.le
  have hz := hb hρ hρl e α ν β w he hα hν hβ hw
  have applyMark (P Z : ℕ → ℂ)
      (hP : ∀ m : ℕ, 0 < m → (m:ℝ)≤y → ‖P m‖≤K*profileMass y m)
      (hZ : ∀ m p : ℕ, 0 < m → (m:ℝ)≤y → p ∈ freshPrimes y m → ‖Z p‖≤B) :
      ‖markProfile l y L Z P n‖ ≤ K*((1+B*D)^2+(1+B*D))*profileMass y n := by
    have hh := label_stability hy hL hD hK hB (profileMass y) P (fun _ => 0) Z hsize
      (fun r m hm hmy => hd r m hm hmy hy hL) hZ (by simpa using hP) l n hn hny
    simpa only [markProfile_zero,sub_zero] using hh
  exact ⟨applyMark _ _ (fun m hm hmy => (hs m hm hmy).1) (fun m p hm hmy hp => (hz m p hm hmy hp).1),
    applyMark _ _ (fun m hm hmy => (hs m hm hmy).2) (fun m p hm hmy hp => (hz m p hm hmy hp).2)⟩

end FortyBoxGram
end
