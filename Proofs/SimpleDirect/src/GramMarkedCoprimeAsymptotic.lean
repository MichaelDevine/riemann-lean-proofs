/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPublicMonomial
import GramLabelStability
import GramMarkPhaseBound

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open Complex BHB.MTP
noncomputable section
namespace FortyBoxGram
open FortyBoxMarked Physical

def monoTaper (j : ℕ) (y : ℝ) (k : ℕ) : ℂ :=
  (((Real.log (y/k)/Real.log y)^(j+1):ℝ):ℂ)

def baseA (j : ℕ) (y : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (monoNorm j:ℂ)*((((n:ℝ)/φ n:ℝ):ℂ)*
     Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap j) (Real.log y) s (Real.log (y/n)))

def baseQ (j : ℕ) (y : ℝ) (e α ν β w : ℂ) (n : ℕ) : ℂ :=
  (monoNorm j:ℂ)*((((n:ℝ)/φ n:ℝ):ℂ)*
     Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) (Real.log y) e α ν β w
        (Real.log (y/n)))

/-- The complete left and right physical marked coprime sums. Their
arithmetic main terms are the finite signed shifts of the explicit
public AAm/QQm profiles. Errors are bounded in the original BHB
envelopes after any zero-, one-, or two-mark row, uniformly up to n=y. -/
theorem physical_marked_coprime_asymptotic (hRH : RiemannHypothesis) (j : ℕ) :
    ∃ C Y : ℝ, 0≤C ∧ ∀ {y L ρ : ℝ}, Y≤y → 1≤Real.log y →
      Real.log y≤L → 0 < ρ → ρ*Real.log y≤1/100 →
      ∀ (e α ν β w : ℂ), ‖e‖≤6*ρ → ‖α‖≤ρ → ‖ν‖≤ρ → ‖β‖≤ρ → ‖w‖≤ρ →
      ∀ (l : Label) (n : ℕ), 0 < n → (n:ℝ)≤y →
      let C₁ := aWeight (e+w)
      let C₂ := qWeight (taup e α ν β w)
      let F := fun k => monoTaper j y k*(l.weight L k:ℂ)
      ‖cutSum y C₁ F n-markProfile l y L (phaseCoeff C₁) (baseA j y (e+w)) n‖≤C*errA y n ∧
      ‖cutSum y C₂ F n-markProfile l y L (phaseCoeff C₂) (baseQ j y e α ν β w) n‖≤C*errQ y ρ n := by
  obtain ⟨A,hA,ha⟩ := mono_A_asymp hRH j
  obtain ⟨Q,Y,hQ,hq⟩ := mono_Q_asymp hRH j
  obtain ⟨D,hD,hd⟩ := fresh_error_profiles
  obtain ⟨B,hB,hb⟩ := physical_phase_bound
  let K := max A Q
  have hK : 0≤K := hA.trans (le_max_left _ _)
  refine ⟨K*((1+B*D)^2+(1+B*D)),max Y 2,by positivity,?_⟩
  intro y L ρ hY hy hL hρ hρl e α ν β w he hα hν hβ hw l n hn hny
  dsimp only
  have hy2 := (le_max_right Y 2).trans hY
  have hy1 : 1≤y := by linarith
  have hlog : 0≤Real.log y := by linarith
  have hlam : ‖e+w‖*Real.log y≤1/10 := by
    have h₁ : ‖e+w‖≤7*ρ := (norm_add_le _ _).trans (by linarith)
    calc _ ≤ (7*ρ)*Real.log y := mul_le_mul_of_nonneg_right h₁ hlog
         _ ≤ _ := by linarith only [hρl]
  let C₁ := aWeight (e+w)
  let C₂ := qWeight (taup e α ν β w)
  have hsA (m : ℕ) : 0≤errA y m := SN.errA_nonneg hy1 m
  have hsQ (m : ℕ) : 0≤errQ y ρ m := (hsA m).trans (SN.errA_le_errQ hy1 hρ.le m)
  have ha' (m : ℕ) (hm : 0 < m) (hmy : (m:ℝ)≤y) :
      ‖cutSum y C₁ (monoTaper j y) m-baseA j y (e+w) m‖≤K*errA y m :=
    (ha y hy2 (e+w) hlam m hm hmy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hsA m))
  have hq' (m : ℕ) (hm : 0 < m) (hmy : (m:ℝ)≤y) :
      ‖cutSum y C₂ (monoTaper j y) m-baseQ j y e α ν β w m‖≤K*errQ y ρ m :=
    (hq y ((le_max_left _ _).trans hY) ρ hρ hρl e α ν β w he hα hν hβ hw m hm hmy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hsQ m))
  rw [cut_markProfile l y L C₁ _ (aWeight_mul _),cut_markProfile l y L C₂ _ (qWeight_mul _)]
  have hh := hb hρ hρl e α ν β w he hα hν hβ hw
  constructor
  · exact label_stability hy hL hD hK hB (errA y) _ _ _ (fun m _ _ => hsA m)
      (fun r m hm hmy => (hd r m hm hmy hy hL hρ.le).1)
      (fun m p hm hmy hp => (hh m p hm hmy hp).1) ha' l n hn hny
  · exact label_stability hy hL hD hK hB (errQ y ρ) _ _ _ (fun m _ _ => hsQ m)
      (fun r m hm hmy => (hd r m hm hmy hy hL hρ.le).2)
      (fun m p hm hmy hp => (hh m p hm hmy hp).2) hq' l n hn hny

end FortyBoxGram
end
