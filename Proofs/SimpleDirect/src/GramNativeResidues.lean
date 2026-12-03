/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import MarkedBoundedPhysical

noncomputable section
namespace FortyBoxGram.Native

/-- The homogeneous cubic part of the actual BHB gamma bracket. -/
def brTop (x y : ℝ) : ℝ :=
  (x*y+(1-y)*(1-x))*((1-x-y)/2) - (1-x-y)^3/6

theorem br_exact (l x y : ℝ) :
    BHB.M2.Br l (l*x) (l*y) = l^3 * brTop x y +
      BHB.M2.stj 0 * l^2 * (x*y+(1-y)*(1-x))
      - 2*BHB.M2.stj 1*l*(1-x-y) + 2*BHB.M2.stj 2 := by
  unfold BHB.M2.Br brTop
  ring

/-- The linear spectral shifts in the two swapped J terms have numerator
vanishing to first order. Their quadratic Taylor coefficient therefore uses
the cubic Taylor coefficient of the exponential numerator. -/
def j2 (a b x y : ℝ) : ℝ :=
  ((-b*x-a*y)^3 - (-a*(1-x)-b*(1-y))^3)/(6*(a+b))

/-- The four nodes here are the exact four finite-difference nodes in sumJ.
The identity holds term by term on arbitrary coprime log pairs (x,y). -/
theorem j_nodes_eq_br (x y : ℝ) :
    j2 2 5 x y - j2 2 4 x y - j2 1 5 x y + j2 1 4 x y = brTop x y := by
  norm_num [j2,brTop]
  <;> ring

/-- A, B, C lie in the three differentiating directions of the HLZ kernel.
D=ν-w is transverse to all three. -/
def coords (α ν β w : ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (α-w,w,ν+β-w,ν-w)

theorem coords_increment (α ν β w s t u : ℂ) :
    coords (α+s+t) (ν+t) (β+u) (w+t) =
      (α-w+s,w+t,ν+β-w+u,ν-w) := by
  unfold coords
  exact Prod.ext (by dsimp; ring) (Prod.ext (by rfl) (Prod.ext (by dsimp; ring) (by dsimp; ring)))

/-- The product of the AAm and QQm convolution transfer functions, with
the common-divisor integration, before the ε contour is taken. -/
def raw (S U E a b c d : ℂ) : ℂ :=
  (S+E+b)*(U-b)*(U+c)*(U+a)/((S+U)*(U-E-b)*(U+d))

def iBase (S U a b c d : ℂ) : ℂ :=
  (b+d)*(S+b)*(U+a)*(U+c)/((a+b)*(b+c)*(S+U)*(U+d))

theorem three_residues (S U a b c d : ℂ)
    (h₁ : U-b ≠ 0) (h₂ : U+a ≠ 0) (h₃ : U+c ≠ 0) :
    (b+d)/((a+b)*(b+c)) * raw S U 0 a b c d = iBase S U a b c d ∧
    (d-a)/((-a-b)*(c-a)) * raw S U (-a-b) a b c d = iBase S U (-b) (-a) c d ∧
    (d-c)/((-b-c)*(a-c)) * raw S U (-b-c) a b c d = iBase S U a (-c) (-b) d := by
  have c₂ : U-(-a-b)-b = U+a := by ring
  have c₃ : U-(-b-c)-b = U+c := by ring
  simp only [raw,iBase,add_zero,sub_zero,c₂,c₃,div_eq_mul_inv,mul_inv_rev]
  constructor
  · linear_combination (norm := ring) ((b+d)*(S+b)*(U+a)*(U+c) *
      ((a+b)⁻¹*(b+c)⁻¹*(S+U)⁻¹*(U+d)⁻¹)) * (mul_inv_cancel₀ h₁)
  constructor
  · have e₁ : -b + -a = -a-b := by ring
    have e₂ : -a+c = c-a := by ring
    have e₃ : U + -b = U-b := by ring
    rw [e₁,e₂,e₃]
    linear_combination (norm := ring) ((d-a)*(S-a)*(U-b)*(U+c) *
      ((-a-b)⁻¹*(c-a)⁻¹*(S+U)⁻¹*(U+d)⁻¹)) * (mul_inv_cancel₀ h₂)
  · have e₁ : -c + -b = -b-c := by ring
    have e₂ : a + -c = a-c := by ring
    have e₃ : U + -b = U-b := by ring
    rw [e₁,e₂,e₃]
    linear_combination (norm := ring) ((d-c)*(S-c)*(U-b)*(U+a) *
      ((-b-c)⁻¹*(a-c)⁻¹*(S+U)⁻¹*(U+d)⁻¹)) * (mul_inv_cancel₀ h₃)

def left (ψ : ℂ → ℂ) (H S b : ℂ) : ℂ := H-ψ (S+b)

def right (ψ : ℂ → ℂ) (H U a c d : ℂ) : ℂ :=
  H+ψ (U+d)-ψ (U+a)-ψ (U+c)

def rawRight (ψ : ℂ → ℂ) (H U E a b c d : ℂ) : ℂ :=
  H+ψ (U-E-b)-ψ (U-b)+ψ (U+d)-ψ (U+c)-ψ (U+a)

/-- Each unmatched marker has these three limits individually, for any
profile ψ. The common left-right marker is unchanged at all three poles. -/
theorem mark_residues (ψ : ℂ → ℂ) (H S U a b c d : ℂ) :
    (left ψ H S (0+b),rawRight ψ H U 0 a b c d) = (left ψ H S b,right ψ H U a c d) ∧
    (left ψ H S ((-a-b)+b),rawRight ψ H U (-a-b) a b c d) =
      (left ψ H S (-a),right ψ H U (-b) c d) ∧
    (left ψ H S ((-b-c)+b),rawRight ψ H U (-b-c) a b c d) =
      (left ψ H S (-c),right ψ H U a (-b) d) := by
  have e₁ : U-(-a-b)-b = U+a := by ring
  have e₂ : U-(-b-c)-b = U+c := by ring
  have e₃ : (-a-b)+b = -a := by ring
  have e₄ : (-b-c)+b = -c := by ring
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · simp only [zero_add]
  · dsimp only [rawRight,right]
    rw [sub_zero]
    ring
  · simp only [e₃]
  · dsimp only [rawRight,right]
    rw [e₁,← sub_eq_add_neg U b]
    ring
  · simp only [e₄]
  · dsimp only [rawRight,right]
    rw [e₂,← sub_eq_add_neg U b]
    ring

end FortyBoxGram.Native
end
