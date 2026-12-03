/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPoleProfiles
import GramPhysicalPulse

open MeasureTheory Filter Topology Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def iPulse (a b c : ℂ) (k : PrimeRole) (x : ℝ) :=
  localLimit (-exp (-b*(x:ℂ))) (1-exp (-a*(x:ℂ))-exp (-c*(x:ℂ))) k

def jPulse (a b : ℂ) (k : PrimeRole) (x : ℝ) :=
  localLimit (-exp (-a*(x:ℂ))) (-exp (-b*(x:ℂ))) k

theorem i_pulse_three (a b c : ℂ) (k : PrimeRole) (x : ℝ) :
    pulseFunction 0 (a+b) b c b k x=iPulse a b c k x ∧
    pulseFunction (-a-b) (a+b) b c b k x=iPulse (-b) (-a) c k x ∧
    pulseFunction (-b-c) (a+b) b c b k x=iPulse a (-c) (-b) k x := by
  simp only [pulseFunction,iPulse,msh,zero_add,sub_self,zero_sub,sub_zero,zero_mul,exp_zero,neg_neg]
  have h1 : b-(a+b) = -a := by ring
  have h2 : (-a-b)+b = -a := by ring
  have h3 : (-b-c)+b = -c := by ring
  rw [h1,h2,h3]
  cases k <;> simp [localLimit] <;> ring_nf <;> simp

theorem j_pulse (a b : ℂ) (k : PrimeRole) (x : ℝ) :
    pulseFunction 0 (a+b) 0 0 a k x=jPulse a b k x := by
  have he : a-(a+b) = -b := by ring
  simp only [pulseFunction,jPulse,msh,zero_add,sub_self,sub_zero,he,zero_add]
  cases k <;> simp [localLimit] <;> ring

def leftI (i : ℕ) (θ : ℝ) (b : ℂ) (v : ℝ) : ℂ := derivMon i θ v+b*valMon i θ v
def rightI (j : ℕ) (θ : ℝ) (a c : ℂ) (v : ℝ) : ℂ :=
  derivMon j θ v+(a+c)*valMon j θ v+(a*c)*primMon j θ v

theorem gamma_QQ (j : ℕ) {θ v : ℝ} (hθ : 0<θ) (hv : 0≤v) (a b : ℂ) :
    (monoNorm j:ℂ)*Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ 0 (a+b) 0 0 a v =
      leftI j θ b v := by
  have HD (t : ℝ) (_ : 0≤t) : Dker 0 (a+b) 0 0 a t=b+0+b*0*(t:ℂ) := by
    simp [Dker,x1,x2,x3,cv]
    <;> ring
  simpa only [leftI,add_zero,mul_zero,zero_mul] using affine_QQm j hθ hv 0 (a+b) 0 0 a b 0 HD

theorem pole_QQ_three (j : ℕ) {θ v : ℝ} (hθ : 0<θ) (hv : 0≤v) (a b c : ℂ) :
    (monoNorm j:ℂ)*Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ 0 (a+b) b c b v =
      rightI j θ a c v ∧
    (monoNorm j:ℂ)*Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ (-a-b) (a+b) b c b v =
      rightI j θ (-b) c v ∧
    (monoNorm j:ℂ)*Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ (-b-c) (a+b) b c b v =
      rightI j θ a (-b) v := by
  exact ⟨affine_QQm j hθ hv _ _ _ _ _ _ _ (fun t ht => (affine_three a b c ht).1),
    affine_QQm j hθ hv _ _ _ _ _ _ _ (fun t ht => (affine_three a b c ht).2.1),
    affine_QQm j hθ hv _ _ _ _ _ _ _ (fun t ht => by simpa only [sub_eq_add_neg] using (affine_three a b c ht).2.2)⟩
end FortyBoxGram.Physical
end
