/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import PackedRowSound
import RitzInteger

namespace FortyBoxRitzInt

def digits (base bias : Int) : Nat → Int → List Int
  | 0,_ => []
  | k+1,z => ((z+bias)%base-bias)::digits base bias k ((z+bias)/base)

theorem digits_pack {base bias : Int} (hb : 0<base) (f : Nat → Int) (n : Nat)
    (hf : ∀ j<n,0≤f j+bias ∧ f j+bias<base) :
    digits base bias n (PackedRows.pack base f n) = (List.range n).reverse.map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := hf n (by omega)
    let p := PackedRows.pack base f n
    have e : f n+base*p+bias = (f n+bias)+base*p := by ring
    have low : (f n+base*p+bias)%base-bias=f n := by
      rw [e,Int.add_mul_emod_self_left,Int.emod_eq_of_lt h.1 h.2]
      omega
    have high : (f n+base*p+bias)/base=p := by
      rw [e,Int.add_mul_ediv_left _ _ hb.ne',Int.ediv_eq_zero_of_lt h.1 h.2,zero_add]
    change ((f n+base*p+bias)%base-bias)::digits base bias n ((f n+base*p+bias)/base)=_
    rw [low,high]
    change f n::digits base bias n (PackedRows.pack base f n)=_
    rw [ih (fun j hj => hf j (by omega))]
    simp [List.range_succ]

/-- One large integer dot yields an entire column tile of the product. The
radix exceeds twice an entrywise absolute product bound. Tiles cap the size
of the transient integer and do not affect the arithmetic. -/
def packedMul (a b : IM) : IM := Id.run do
  let n := a.size
  let k := ((a[0]?).getD #[]).size
  let m := ((b[0]?).getD #[]).size
  let sizeA := maxRow a
  let sizeB := b.foldl (fun mb row => row.foldl (fun v x => max v x.natAbs) mb) 0
  let h := sizeA*sizeB
  let bias : Int := Int.ofNat h
  let base := two ((2*h).log2+1)
  let mut out : IM := Array.replicate n #[]
  for offset in [0:m:48] do
    let len := min 48 (m-offset)
    let bp := (Array.range k).map fun l => PackedRows.pack base (fun j => get b l (offset+j)) len
    for i in [:n] do
      let z := sumN k fun l => get a i l*(bp[l]?.getD 0)
      let tile := (digits base bias len z).reverse.toArray
      out := out.setIfInBounds i (((out[i]?).getD #[])++tile)
  return out

example : packedMul #[#[1,2],#[-2,3]] #[#[3,4],#[-1,2]] = #[#[1,8],#[-9,-2]] := by
  decide +kernel

end FortyBoxRitzInt
