/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Nodal hats in the ten-bin causal matrix expressed in the two native
   prime letters on adjacent cells. -/
import FrontierWords

noncomputable section
open Distinct67 FrontierWords
namespace FrontierCausalTents

def descending (d : ℕ) (x : ℝ) :=
  (1-(FrontierWords.center d:ℝ))*taper (2*d) x-taper (2*d+1) x

def ascending (d : ℕ) (x : ℝ) :=
  (FrontierWords.center d:ℝ)*taper (2*d) x+taper (2*d+1) x

private theorem tapers (d : ℕ) (x : ℝ) :
    taper (2*d) x = (if d/10 ≤ x ∧ x < ((d:ℝ)+1)/10 then 1 else 0) ∧
    taper (2*d+1) x = (if d/10 ≤ x ∧ x < ((d:ℝ)+1)/10 then
      10*x-d-(FrontierWords.center d:ℝ) else 0) := by
  have a : 2*d/2=d := by omega
  have b : (2*d+1)/2=d := by omega
  have c : (2*d)%2=0 := by omega
  have e : (2*d+1)%2≠0 := by omega
  simp only [taper,Set.indicator,Set.mem_Ico,left,right,affine,a,b,c,e,ite_true,ite_false,and_self]

theorem arms (d : ℕ) (x : ℝ) :
    descending d x = (if (d:ℝ)/10 ≤ x ∧ x < ((d:ℝ)+1)/10 then 1-(10*x-d) else 0) ∧
    ascending d x = (if (d:ℝ)/10 ≤ x ∧ x < ((d:ℝ)+1)/10 then 10*x-d else 0) := by
  obtain ⟨ha,hb⟩ := tapers d x
  unfold ascending descending
  rw [ha,hb]
  split_ifs <;> constructor <;> ring

theorem hat_arms (d : ℕ) (x : ℝ) (hx : 0 < x) :
    hat 10 d x = descending d x + (if d=0 then 0 else ascending (d-1) x) := by
  rw [(arms d x).1]
  cases d with
  | zero =>
    simp only [hat,ite_true,Nat.cast_ofNat,Nat.cast_zero,zero_div,zero_add,add_zero,sub_zero]
    by_cases he : x < 1/10
    · rw [if_pos ⟨hx,he.le⟩, if_pos ⟨hx.le,he⟩]
    · rw [if_neg (show ¬ (0 ≤ x ∧ x < 1/10) from fun a => he a.2)]
      split_ifs with h₀
      · linarith [h₀.2]
      · rfl
  | succ d =>
    rw [if_neg (Nat.succ_ne_zero d), Nat.succ_sub_one, (arms d x).2]
    simp only [hat,Nat.succ_ne_zero,ite_false,Nat.cast_ofNat,Nat.cast_succ]
    by_cases ha : x < (d:ℝ)/10
    · rw [if_neg (fun a => (show x < ((d:ℝ)+1)/10 by linarith).not_ge a.1),
          if_neg (fun a => ha.not_ge a.1), abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    by_cases hb : x < ((d:ℝ)+1)/10
    · rw [if_neg (fun a => hb.not_ge a.1), if_pos ⟨le_of_not_gt ha,hb⟩,
          abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    by_cases hc : x < ((d:ℝ)+1+1)/10
    · rw [if_pos ⟨le_of_not_gt hb,hc⟩, if_neg (fun a => hb a.2),
          abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
    · rw [if_neg (fun a => hc a.2), if_neg (fun a => hb a.2),
          abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      ring

#print axioms hat_arms
end FrontierCausalTents
end
