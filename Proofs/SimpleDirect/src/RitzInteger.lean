/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Mathlib

namespace FortyBoxRitzInt

abbrev IM := Array (Array Int)
def get (a : IM) (i j : Nat) : Int := ((a[i]?).getD #[])[j]?.getD 0
def make (n m : Nat) (f : Nat → Nat → Int) : IM :=
  (Array.range n).map fun i => (Array.range m).map (f i)
def put (a : IM) (i j : Nat) (v : Int) : IM :=
  a.setIfInBounds i (((a[i]?).getD #[]).setIfInBounds j v)
def sumN (n : Nat) (f : Nat → Int) : Int :=
  (Array.range n).foldl (fun s i => s+f i) 0
def dot (a b : IM) (i j k : Nat) : Int := sumN k fun l => get a i l * get b j l
def two (b : Nat) : Int := (2:Int)^b
def nearest (a b : Int) : Int := (2*a+b)/(2*b)
def scaled (a : IM) (p : Int) : IM := a.map fun row => row.map (p*·)

def signs (count : Nat) : Array Int := Id.run do
  let mut state : Nat := 263296074873031090025929949967981950777
  let mut signs : Array Int := #[]
  for _ in [:((count+1)/2)] do
    state := (state*47026247687942121848144207491837523525+
      321827732874612774030282128681016837107) % 2^128
    let x := ((state >>> 64) ^^^ state) % 2^64
    let r := state >>> 122
    let u := ((x >>> r) ||| (x <<< ((64-r)%64))) % 2^64
    signs := signs.push (2*((u >>> 31)%2:Int)-1)
    signs := signs.push (2*((u >>> 63)%2:Int)-1)
  return signs.extract 0 count

/-- The returned factors are trial integers. A separate row check bounds their
actual residual, so square-root rounding need not preserve definiteness. -/
def trialLower (a : IM) (inputBits workBits : Nat) : Option IM := Id.run do
  let n := a.size
  let scale := two (2*workBits-inputBits)
  let mut rows := make n n fun _ _ => 0
  for j in [:n] do
    let s := get a j j*scale-dot rows rows j j j
    if s ≤ 0 then return none
    let d : Int := Int.ofNat (Nat.sqrt s.toNat)
    if d=0 then return none
    rows := put rows j j d
    for i in [j+1:n] do
      let z := get a i j*scale-dot rows rows i j j
      rows := put rows i j (nearest z d)
  return some rows

def maxRow (a : IM) : Nat :=
  a.foldl (fun m row => max m (row.foldl (fun x e => x + e.natAbs) 0)) 0

def residual (a lower : IM) (inputBits workBits : Nat) : IM :=
  make a.size a.size fun i j =>
    get a i j * two (2*workBits-inputBits) - dot lower lower i j a.size

structure SignReceipt where
  guard : Nat
  traceT : Int
  traceWW : Int
  deriving DecidableEq

/-- Columns of the short sign factor are supplied as rows, as in the archive.
TraceT is measured in 2^-83, traceWW in 2^-92 and guard in 2^-220. -/
def signReceipt (core factorRows : IM) (sign : Int) (jitterBits : Nat) : Option SignReceipt := Id.run do
  let n := core.size
  let opp := make n n fun i j =>
    sumN factorRows.size fun k => get factorRows k i*get factorRows k j
  let trial := make n n fun i j =>
    sign*two (92-83)*get core i j + get opp i j +
      (if i=j then two (92-jitterBits) else 0)
  match trialLower trial 92 110 with
  | none => return none
  | some lower =>
    return some ⟨maxRow (residual trial lower 92 110),
      sumN n (fun i => get core i i),sumN n (fun i => get opp i i)⟩

example : nearest (-7) 2 = -3 ∧ nearest 7 2 = 4 := by decide +kernel
example : signs 16 = #[-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1,-1,-1] := by decide +kernel
example : trialLower #[#[2,1],#[1,2]] 0 6 = some #[#[90,0],#[46,77]] := by decide +kernel
example : maxRow (residual #[#[2,1],#[1,2]] #[#[90,0],#[46,77]] 0 6)=191 := by decide +kernel

end FortyBoxRitzInt
