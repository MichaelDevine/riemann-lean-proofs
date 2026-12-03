-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ZenodoM20Sums
import ZenodoM20Forms

namespace ZenodoM20

/-- Derivative orders 1,2,3, with successive weights x,x²,x³,x⁴. -/
def deriv (i : Nat) := i / 4 + 1
def degree (i : Nat) := i % 4 + 1
def meanDeriv (i : Nat) : ℚ :=
  (-1 : ℚ)^(deriv i - 1) * (1/((deriv i+1 : Nat) : ℚ) + theta/(degree i+1 : Nat))

/-- Bui--Goldston--Milinovich--Montgomery, differentiated polynomial formula
for unsigned derivatives at zero shifts. -/
def derivGram (i j : Nat) : ℚ :=
  let m := deriv i
  let n := deriv j
  let d := degree i
  let e := degree j
  sums (fun u => sums (fun v =>
    let k := 1-u
    let l := 1-v
    let p : ℚ := (d^u * e^v : Nat)
    let uv := p / (d+e-u-v+1 : Nat)
    let hp := p / ((d-u+1)*(e-v+1) : Nat)
    let z : ℚ := (-1 : ℚ)^(m+n) * (m^k*n^l : Nat) * theta^(k+l)
    let rt := z / (m+n-k-l+1 : Nat)
    let sep := z / ((m-k+1)*(n-l+1) : Nat)
    uv*(rt-sep)/theta + hp*rt) 2) 2

def lo (i : Nat) : ℚ := h*i/20
def hi (i : Nat) : ℚ := h*(i+1 : Nat)/20

/-- Exact monomial integral on [l,u] against ((1-x/h)/h)^d. -/
def binIntegral (k : Nat) (l u : ℚ) (d : Nat) : ℚ :=
  sums (fun j => (-1 : ℚ)^j * (Nat.choose d j : ℚ) *
    (u^(k+j+1)-l^(k+j+1)) / ((k+j+1 : Nat) : ℚ) / h^(d+j)) (d+1)

def primeMean (i : Nat) : ℚ := -binIntegral 1 (lo i) (hi i) 1
def primeDiagonal (i : Nat) : ℚ := binIntegral 1 (lo i) (hi i) 2

def cutoffPower (d : Nat) (l u : ℚ) : ℚ :=
  sums (fun j => (-1 : ℚ)^j * (Nat.choose d j : ℚ) / theta^j * binIntegral j l u 1) (d+1)

/-- Reflected derivative-prime formula, including a bin that straddles theta. -/
def reflected (i j : Nat) : ℚ :=
  let m := deriv i
  let d := degree i
  let I := theta/(d+1 : Nat)
  let l := lo j
  let u := hi j
  let g := (1/((m+1 : Nat) : ℚ)+I)*binIntegral 0 l u 1 -
      (1+I)*binIntegral m l u 1 - binIntegral (m+1) l u 1/(m+1 : Nat)
  let c := if l < theta then cutoffPower d l (min u theta)/(m+1 : Nat)
      + I*cutoffPower (d+1) l (min u theta) else 0
  (-1 : ℚ)^(m-1) * (g-c)

/-- Coefficient contraction after cancellation of the unknown forward products.
The norm of each prime coordinate occurs once, split equally between the
real and imaginary coefficients. All input functions use zero-based indices. -/
def contract (μA : Nat → ℚ) (G : Nat → Nat → ℚ) (μW D : Nat → ℚ)
    (R : Nat → Nat → ℚ) : ℚ :=
  realEntry 0 0
    + sums (fun i => 2*realEntry 0 (1+i)*μA i) 12
    + sums (fun i => sums (fun j => realEntry (1+i) (1+j)*G i j) 12) 12
    + sums (fun j => 2*realEntry 0 (13+j)*μW j
        + (realEntry (13+j) (13+j)+imagEntry (12+j) (12+j))*D j/2) 20
    + sums (fun i => sums (fun j => 2*realEntry (1+i) (13+j)*R i j) 20) 12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem expectation_eq : contract meanDeriv derivGram primeMean primeDiagonal reflected = E := by
  decide +kernel

end ZenodoM20
