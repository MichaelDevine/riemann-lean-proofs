/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import MarkedBoundedPhysical
open Complex BHB.MTP

noncomputable section
namespace FortyBoxGram.Native

def wave (c : ℂ) (v : ℝ) : ℂ := exp (-c*(v:ℂ))
def pulse (u c : ℂ) (v : ℝ) : ℂ := u * wave c v
def merge (f g : ℝ → ℂ) (v : ℝ) : ℂ := f v + g v + cv f g v
def twoPulse (a c d : ℂ) := merge (pulse a 0) (pulse (c-d) d)

theorem divided_wave (a b : ℂ) (v : ℝ) :
    (a-b)*cv (wave a) (wave b) v = wave b v-wave a v := by
  by_cases h : a=b
  · subst b; simp
  have hn : -a ≠ -b := fun he => h (neg_inj.mp he)
  unfold wave
  rw [cv_exp_exp hn]
  field_simp [sub_ne_zero.mpr hn]
  <;> ring

theorem merge_cancel (u a b : ℂ) :
    merge (pulse u a) (pulse (a-b) b) = pulse (u+a-b) b := by
  funext v
  unfold merge pulse
  rw [cv_const_mul_left,CV.cv_const_mul_right]
  linear_combination (norm := ring) u * divided_wave a b v

theorem merge_comm (f g : ℝ → ℂ) : merge f g = merge g f := by
  funext v; unfold merge; rw [cv_comm f g]; ring

private theorem d123 (e α ν β w : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    Dker e α ν β w v = merge (merge (x1 e w) (x2 ν β w)) (x3 α w) v := by
  have h1 := continuous_x1 e w
  have h2 := continuous_x2 ν β w
  have h3 := continuous_x3 α w
  unfold Dker merge
  have h12 : Continuous (fun t => x1 e w t + x2 ν β w t) := h1.add h2
  rw [cv_add_left h12 (continuous_cv h1 h2) h3,
      cv_add_left h1 h2 h3,cv_assoc h1 h2 h3 hv]
  ring

private theorem d132 (e α ν β w : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    Dker e α ν β w v = merge (merge (x1 e w) (x3 α w)) (x2 ν β w) v := by
  have h1 := continuous_x1 e w
  have h2 := continuous_x2 ν β w
  have h3 := continuous_x3 α w
  have he : cv (x3 α w) (x2 ν β w) = cv (x2 ν β w) (x3 α w) :=
    funext (cv_comm _ _)
  unfold Dker merge
  have h13 : Continuous (fun t => x1 e w t + x3 α w t) := h1.add h3
  rw [cv_add_left h13 (continuous_cv h1 h3) h2,
      cv_add_left h1 h3 h2,cv_assoc h1 h3 h2 hv,he]
  ring

theorem dker_at_poles (a b c d : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    Dker 0 (a+b) (d+b) (c-d) b v = twoPulse a c d v ∧
    Dker (-a-b) (a+b) (d+b) (c-d) b v = twoPulse (-b) c d v ∧
    Dker (-b-c) (a+b) (d+b) (c-d) b v = twoPulse a (-b) d v := by
  have h2 : x2 (d+b) (c-d) b = pulse (c-d) d := by
    funext t; unfold x2 pulse wave; rw [show b-(d+b) = -d by ring]
  have h3 : x3 (a+b) b = pulse a 0 := by
    funext t; simp [x3,pulse,wave]
  have h10 : x1 0 b = pulse 0 0 := by funext t; simp [x1,pulse]
  have h1a : x1 (-a-b) b = pulse (-a-b) a := by
    funext t; unfold x1 pulse wave; rw [show (-a-b)+b = -a by ring]
  have h1c : x1 (-b-c) b = pulse (-b-c) c := by
    funext t; unfold x1 pulse wave; rw [show (-b-c)+b = -c by ring]
  have hzero : merge (pulse 0 0) (pulse a 0) = pulse a 0 := by
    funext t; unfold merge pulse; rw [cv_const_mul_left]; ring
  have hmid : merge (pulse (-a-b) a) (pulse a 0) = pulse (-b) 0 := by
    simpa only [sub_zero,show (-a-b)+a = -b by ring] using merge_cancel (-a-b) a 0
  have hlast : merge (pulse (-b-c) c) (pulse (c-d) d) = pulse (-b-d) d := by
    simpa only [show (-b-c)+c = -b by ring] using merge_cancel (-b-c) c d
  refine ⟨?_,?_,?_⟩
  · rw [d132 _ _ _ _ _ hv,h10,h2,h3,hzero]; rfl
  · rw [d132 _ _ _ _ _ hv,h1a,h2,h3,hmid]; rfl
  · rw [d123 _ _ _ _ _ hv,h1c,h2,h3,hlast,merge_comm]; rfl
end FortyBoxGram.Native
end
