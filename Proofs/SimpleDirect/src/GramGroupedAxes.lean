/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramAxisIntegral

open MeasureTheory
open scoped BigOperators Real
noncomputable section
namespace FortyBoxGram.Native

def axisDegree {d : ℕ} (p : Fin d → ℕ) : ℕ := (∑ i,p i)+d

def axisFac {d : ℕ} (p : Fin d → ℕ) : ℝ := ∏ i,((p i).factorial:ℝ)

def axisMoment {d : ℕ} (p : Fin d → ℕ) (m : ℕ) (R : ℝ) : ℝ :=
  ∫ x in Set.Ici (0:Fin d → ℝ), (∏ i,(x i)^(p i))*(if ∑ i,x i≤R then (R-∑ i,x i)^m else 0)

theorem axis_all {d : ℕ} (p : Fin d → ℕ) (m : ℕ) (R : ℝ) :
    axisMoment p m R=if 0≤R then axisFac p*(m.factorial:ℝ)*R^(axisDegree p+m)/((axisDegree p+m).factorial:ℝ) else 0 := by
  by_cases h : 0≤R
  · rw [if_pos h]; exact axis_integral d p m h
  · rw [if_neg h]
    unfold axisMoment
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hn : 0≤∑ i,x i := Finset.sum_nonneg fun i _ => hx i
    rw [if_neg (by linarith : ¬ ∑ i,x i≤R),mul_zero]

def groupedAxes {d e f : ℕ} (p : Fin d → ℕ) (q : Fin e → ℕ) (h : Fin f → ℕ) (m n : ℕ) (θ : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..θ, ∫ u in Set.Ici (0:Fin f → ℝ), (∏ i,(u i)^(h i))*
    (axisMoment p m (θ-v-∑ i,u i)*axisMoment q n (θ-v-∑ i,u i))

/-- Exact three-axis simplex transfer, for arbitrary groups and including
the original unmarked common-divisor integration v. After left and right
budget inversions, the shared group's entire effect is diagonalMass. -/
theorem grouped_value {d e f : ℕ} (p : Fin d → ℕ) (q : Fin e → ℕ) (h : Fin f → ℕ) (m n : ℕ)
    {θ : ℝ} (hθ : 0≤θ) :
    let M := axisDegree p+m
    let N := axisDegree q+n
    groupedAxes p q h m n θ =
      (axisFac p*(m.factorial:ℝ)/(M.factorial:ℝ))*(axisFac q*(n.factorial:ℝ)/(N.factorial:ℝ))*
       axisFac h*diagonalMass (axisDegree h+1) M N θ := by
  let M := axisDegree p+m
  let N := axisDegree q+n
  let A := axisFac p*(m.factorial:ℝ)/(M.factorial:ℝ)
  let B := axisFac q*(n.factorial:ℝ)/(N.factorial:ℝ)
  let V := axisDegree h
  have hshape (R : ℝ) : axisMoment p m R*axisMoment q n R =
      if 0≤R then (A*B)*R^(M+N) else 0 := by
    rw [axis_all,axis_all]
    by_cases hr : 0≤R
    · simp only [if_pos hr,pow_add]; dsimp only [A,B,M,N]; ring
    · simp [hr]
  have inner (v : ℝ) (hv : v∈Set.uIcc (0:ℝ) θ) :
      (∫ u in Set.Ici (0:Fin f → ℝ), (∏ i,(u i)^(h i))*
        (axisMoment p m (θ-v-∑ i,u i)*axisMoment q n (θ-v-∑ i,u i))) =
      (A*B*axisFac h*((M+N).factorial:ℝ)/((V+(M+N)).factorial:ℝ))*(θ-v)^(V+(M+N)) := by
    rw [Set.uIcc_of_le hθ] at hv
    have H : (∫ u in Set.Ici (0:Fin f → ℝ), (∏ i,(u i)^(h i))*
       (axisMoment p m (θ-v-∑ i,u i)*axisMoment q n (θ-v-∑ i,u i))) = A*B*axisMoment h (M+N) (θ-v) := by
      unfold axisMoment
      rw [←integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      change (∏ i,(u i)^(h i))*(axisMoment p m (θ-v-∑ i,u i)*axisMoment q n (θ-v-∑ i,u i))=_
      dsimp only
      rw [hshape]
      by_cases hu : ∑ i,u i≤θ-v
      · rw [if_pos hu,if_pos (sub_nonneg.mpr hu)]; ring
      · rw [if_neg hu,if_neg (fun hh => hu (sub_nonneg.mp hh))]; ring
    rw [H,axis_all,if_pos (sub_nonneg.mpr hv.2)]
    dsimp only [V]; ring
  dsimp only
  unfold groupedAxes
  rw [intervalIntegral.integral_congr inner,intervalIntegral.integral_const_mul]
  have tail : (∫ v in (0:ℝ)..θ,(θ-v)^(V+(M+N)))=
      ((V+(M+N)).factorial:ℝ)*θ^(V+(M+N)+1)/((V+(M+N)+1).factorial:ℝ) := by
    simpa only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,Nat.zero_add]
      using beta_int (V+(M+N)) 0 hθ
  rw [tail,diagonal_mass_value _ _ _ hθ]
  change _=A*B*axisFac h*(((M+N).factorial:ℝ)*θ^(M+N+(V+1))/((M+N+(V+1)).factorial:ℝ))
  rw [show M+N+(V+1)=V+(M+N)+1 by omega]
  field_simp <;> ring
end FortyBoxGram.Native
end
