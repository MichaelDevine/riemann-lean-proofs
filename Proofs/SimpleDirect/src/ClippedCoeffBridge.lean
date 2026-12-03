/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Identify sparse signed vertices with the reflected Riesz construction.
-/
import ClippedWordResponse
import M40Clipped

namespace FortyBoxSpline
open M40Ordinary M40Mixed

def pick (d : M40Clipped.Direction) : KnotFunctional :=
  fun k p => if k=d.1 ∧ p=d.2 then 1 else 0

def flat (d : M40Clipped.Direction) (n s q k : ℕ) : ℚ :=
  (20:ℚ)^(s+n)*fact q / (40^n*fact (s+n+q)) * pick d k (s+n+q)

private theorem flat_scale (n s q : ℕ) :
    (20:ℚ)^(s+n)*fact q / (40^n*fact (s+n+q)) =
      40^s*fact q / (2^(n+s)*fact (n+s+q)) := by
  have h : (20:ℚ)^(s+n)/40^n=40^s/2^(n+s) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [Nat.add_comm n s, ← mul_pow, ← pow_add]
    norm_num
  calc
    _ = ((20:ℚ)^(s+n)/40^n)*(fact q/fact (s+n+q)) := by ring
    _ = _ := by rw [h,Nat.add_comm s n]; ring

theorem vertex_flat (d : M40Clipped.Direction) (hd : 0<d.1)
    (n b h s q : ℕ) :
    M40Clipped.vertex d n b h s q = (-1:ℚ)^h * flat d n s q (20-(b+h)) := by
  have he : (b+h+d.1=20 ∧ n+s+q=d.2) ↔
      (20-(b+h)=d.1 ∧ s+n+q=d.2) := by omega
  unfold M40Clipped.vertex flat pick
  rw [flat_scale]
  by_cases hleft : b+h+d.1=20 ∧ n+s+q=d.2
  · have hright := he.mp hleft
    simp only [if_pos hleft,if_pos hright,mul_one]
    ring
  · have hright := mt he.mpr hleft
    simp only [if_neg hleft,if_neg hright,mul_zero]

theorem apply_flat (d : M40Clipped.Direction) (n i k q cut : ℕ) (hi : i≤1) (hk : k≤1) :
    applyCorner (pick d) q n i k cut = flat d n (i+k) q cut := by
  have hi' : fact i=1 := by interval_cases i <;> decide
  have hk' : fact k=1 := by interval_cases k <;> decide
  simp [applyCorner,cornerCoeff,flat,hi',hk']

theorem face_mono (c h i : ℕ) : mono c 0 h i = M40Clipped.face c h i := by
  by_cases hc : c%2=0 <;> cases i with
  | zero => simp [mono,M40Clipped.face,hc]
  | succ i => cases i <;> simp [mono,M40Clipped.face,hc]

theorem truncate_pick_one (d : M40Clipped.Direction) (hd : 0<d.1) (a q : ℕ) :
    cutResponse (pick d) [(a,0)] q=M40Clipped.truncated [a] q d := by
  simp only [cutResponse, oneR, M40Clipped.truncated,M40Clipped.two,
    show List.range (0+2)=[0,1] by decide,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [face_mono,vertex_flat d hd]
  norm_num [apply_flat] <;> ring

theorem truncate_pick_two (d : M40Clipped.Direction) (hd : 0<d.1) (a b q : ℕ) :
    cutResponse (pick d) [(a,0),(b,0)] q=M40Clipped.truncated [a,b] q d := by
  simp only [cutResponse,twoR,M40Clipped.truncated,M40Clipped.two,
    show List.range (0+2)=[0,1] by decide,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [face_mono,vertex_flat d hd]
  norm_num [apply_flat,Nat.add_assoc] <;> ring

theorem truncate_pick_empty (d : M40Clipped.Direction) (hd : d.1<20) (q : ℕ) :
    cutResponse (pick d) [] q=M40Clipped.truncated [] q d := by
  have h : (20:ℕ) ≠ d.1 := by omega
  have h' : d.1 ≠ 20 := by omega
  simp [cutResponse,pick,M40Clipped.truncated,M40Clipped.vertex,h,h']

theorem part_pick (d : M40Clipped.Direction) (hd : 0<d.1) (hd' : d.1<20) (l r : List Nat)
    (hlen : l.length≤2) :
    partResponse (pick d) l r=M40Clipped.part l r d := by
  have he (q : ℕ) : cutResponse (pick d) (l.map (fun c => (c,0))) q =
      M40Clipped.truncated l q d := by
    rcases l with _ | ⟨a,l⟩
    · exact truncate_pick_empty d hd' q
    rcases l with _ | ⟨b,l⟩
    · exact truncate_pick_one d hd a q
    rcases l with _ | ⟨c,l⟩
    · exact truncate_pick_two d hd a b q
    · simp only [List.length_cons] at hlen
      omega
  rcases r with _ | ⟨a,r⟩
  all_goals try (rcases r with _ | ⟨b,r⟩)
  all_goals try (rcases r with _ | ⟨c,r⟩)
  all_goals
    simp only [partResponse,M40Clipped.part,he,θ]
    ring

theorem coeff_pick (d : M40Clipped.Direction) (hd : 0<d.1) (hd' : d.1<20) (w : Word) :
    wordResponse (pick d) w = M40Clipped.coeff w d := by
  cases w <;> simp [wordResponse,M40Clipped.coeff,part_pick d hd hd']

end FortyBoxSpline
