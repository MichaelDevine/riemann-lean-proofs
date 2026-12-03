/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   A finite rational formula for the true detector Gram under RH. -/
import GramContinuumNodes
import GramRationalRays
import GramDetectorMoment
open Complex BHB BHB.MTP
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked FortyBoxGram.Native FortyBoxGram.CubicRays

def ratI (l r : Label) (i j : ℕ) (θ a b c k : ℚ) :=
  evalRays l r i j 4 θ k (qI a b c) (qL b) (qR a c)
def ratJ (l r : Label) (i j : ℕ) (θ a b k : ℚ) :=
  evalRays l r i j 3 θ k (qJ a b) (qL a) (qL b)
def ratThree (l r : Label) (i j : ℕ) (θ a b c : ℚ) :=
  b/((a+b)*(b+c))*ratI l r i j θ a b c 0 +
  (-a)/((-(a+b))*(c-a))*ratI l r i j θ (-b) (-a) c (-a-b) +
  (-c)/((-(b+c))*(a-c))*ratI l r i j θ a (-c) (-b) (-b-c)
def ratPair (l r : Label) (i j : ℕ) (θ a b : ℚ) :=
  (ratJ l r i j θ b a 0 - ratJ l r i j θ (-a) (-b) (-a-b))/(a+b)
def ratFour (f : ℚ→ℚ→ℚ) := f 2 5-f 2 4-f 1 5+f 1 4
def ratEight (g : ℚ→ℚ→ℚ→ℚ) :=
  g 2 5 9-g 1 5 9-g 2 4 9+g 1 4 9-g 2 5 8+g 1 5 8+g 2 4 8-g 1 4 8
def rationalGram (l r : Label) (i j : ℕ) (θ : ℚ) :=
  ratFour (ratPair l r i j θ)+ratEight (ratThree l r i j θ)+ratEight (ratThree r l j i θ)

theorem ratThree_cast (l r : Label) (i j : ℕ) {θ : ℚ} (hθ : 0<θ) (a b c : ℚ) :
    (ratThree l r i j θ a b c:ℂ)=iNode l r i j θ a b c := by
  have I (x y z k : ℚ) : (ratI l r i j θ x y z k:ℂ) = cc (1/1000) 4 (iBeam l r i j θ x y z k) :=
    (i_ray_rational l r i j 4 hθ x y z k (by norm_num)).symm
  unfold ratThree iNode three
  push_cast
  simp only [I,Rat.cast_neg,Rat.cast_sub,Rat.cast_zero]

theorem ratPair_cast (l r : Label) (i j : ℕ) {θ : ℚ} (hθ : 0<θ) (a b : ℚ) :
    (ratPair l r i j θ a b:ℂ)=nodeJ l r i j θ a b := by
  have J (x y k : ℚ) : (ratJ l r i j θ x y k:ℂ) = jBeam l r i j θ x y k :=
    (j_ray_rational l r i j 3 hθ x y k (by norm_num)).symm
  unfold ratPair nodeJ
  push_cast
  simp only [J,Rat.cast_neg,Rat.cast_sub,Rat.cast_zero]

theorem continuum_rational (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : Weight) {θ : ℚ} (hθ : 0<θ) (ht : θ<1/2) :
    continuumValue l r i j θ (1/200)=(rationalGram l r i j θ:ℝ) := by
  rw [native_nodes rh l r hl hr i j wt (by exact_mod_cast hθ) (by simpa using (Rat.cast_lt (K:=ℝ)).mpr ht)]
  have H : (rationalGram l r i j θ:ℂ) =
      four (nodeJ l r i j θ)+diff (iNode l r i j θ)+diff (iNode r l j i θ) := by
    unfold rationalGram ratFour ratEight four diff
    push_cast
    simp only [ratPair_cast _ _ _ _ hθ,ratThree_cast _ _ _ _ hθ,Rat.cast_ofNat,Rat.cast_one]
  rw [←H]
  norm_cast

theorem physical_rational (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : Weight) {θ : ℚ} (hθ : 0<θ) (ht : θ<1/2) :
    Distinct67.MomentLimit wt.toHeightWeight (fun T z =>
      (Mixed.physicalDetector l (Polynomial.X^(i+1)) θ T z*star (Mixed.physicalDetector r (Polynomial.X^(j+1)) θ T z)).re)
      (rationalGram l r i j θ:ℝ) := by
  rw [←continuum_rational rh l r hl hr i j wt hθ ht]
  apply physical_detector_gram rh l r hl hr i j wt (by exact_mod_cast hθ) (by simpa using (Rat.cast_lt (K:=ℝ)).mpr ht) (by norm_num)
  have hθ' : (θ:ℝ)<1/2 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr ht
  linarith

#print axioms physical_rational
end FortyBoxGram.Physical
end
