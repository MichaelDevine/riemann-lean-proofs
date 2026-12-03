/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramExplicitShapes
open MeasureTheory Filter Topology Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def Ishape (l r : Label) (i j : ℕ) (θ : ℝ) (a b c : ℂ) :=
  maskC l r θ (leftI i θ b) (rightI j θ a c) (iPulse a b c)

def Jshape (l r : Label) (i j : ℕ) (θ : ℝ) (a b : ℂ) :=
  maskC l r θ (leftI i θ a) (leftI j θ b) (jPulse a b)

theorem gamma_shape (l r : Label) (i j : ℕ) {θ : ℝ} (hθ : 0<θ) (a b : ℂ) :
    crossLimitC l r i j θ 0 (a+b) 0 0 a=Jshape l r i j θ a b := by
  apply cross_explicit
  · intro v _; simpa only [zero_add,leftI] using pole_left_monomial i hθ a v
  · exact fun v hv => gamma_QQ j hθ hv a b
  · exact j_pulse a b

theorem three_shapes (l r : Label) (i j : ℕ) {θ : ℝ} (hθ : 0<θ) (a b c : ℂ) :
    crossLimitC l r i j θ 0 (a+b) b c b=Ishape l r i j θ a b c ∧
    crossLimitC l r i j θ (-a-b) (a+b) b c b=Ishape l r i j θ (-b) (-a) c ∧
    crossLimitC l r i j θ (-b-c) (a+b) b c b=Ishape l r i j θ a (-c) (-b) := by
  have h1 : -a-b+b= -a := by ring
  have h2 : -b-c+b= -c := by ring
  constructor
  · apply cross_explicit
    · intro v _; simpa only [zero_add,leftI] using pole_left_monomial i hθ b v
    · exact fun v hv => (pole_QQ_three j hθ hv a b c).1
    · exact fun k x => (i_pulse_three a b c k x).1
  constructor
  · apply cross_explicit
    · intro v _; simpa only [h1,leftI] using pole_left_monomial i hθ (-a) v
    · exact fun v hv => (pole_QQ_three j hθ hv a b c).2.1
    · exact fun k x => (i_pulse_three a b c k x).2.1
  · apply cross_explicit
    · intro v _; simpa only [h2,leftI] using pole_left_monomial i hθ (-c) v
    · exact fun v hv => (pole_QQ_three j hθ hv a b c).2.2
    · exact fun k x => (i_pulse_three a b c k x).2.2

theorem jjUnit_three_shapes (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) (a b c : ℂ) (ha : ‖a+b‖≤radius)
    (hb : ‖b‖≤radius) (hc : ‖c‖≤radius) (h1 : a+b≠0) (h2 : b+c≠0) (h3 : a+b≠b+c) :
    jjUnit l r i j θ (a+b) b c b =
      b/((a+b)*(b+c))*Ishape l r i j θ a b c+
      (-a)/((-(a+b))*(c-a))*(exp (-a-b)*Ishape l r i j θ (-b) (-a) c)+
      (-c)/((-(b+c))*(a-c))*(exp (-b-c)*Ishape l r i j θ a (-c) (-b)) := by
  rw [jjUnit_poles rh l r hl hr i j hθ ht _ _ _ _ ha hb hc hb h1 h2 h3]
  obtain ⟨hA,hB,hC⟩ := three_shapes l r i j hθ a b c
  simp only [poleSum,exp_zero,one_mul,show -(a+b)= -a-b by ring,show -(b+c)= -b-c by ring,hA,hB,hC]
  rw [show b-(a+b)= -a by ring,show b+c-(a+b)=c-a by ring,show a+b-(b+c)=a-c by ring]
end FortyBoxGram.Physical
end
