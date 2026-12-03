/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramNativeRayPrices
import GramPatternMatch
import GramPriceTranspose
import GramRationalEndpoint
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Series
open Physical FortyBoxMarked

def tripleBlock (a b c : ℤ) (ls rs : List ℕ) :=
  iPart a b c 0 ls rs++iPart (-b) (-a) c (-a-b) ls rs++iPart a (-c) (-b) (-b-c) ls rs
def pairBlock (a b : ℤ) (ls rs : List ℕ) := jPart a b 0 ls rs++jPart (-b) (-a) (-a-b) ls rs

theorem price_triple (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r) (i j : ℕ) (θ : ℚ) (a b c : ℤ) :
    price (i+1) (j+1) θ (tripleBlock a b c (Mixed.listOfLabel l) (Mixed.listOfLabel r))=
      ratThree l r i j θ a b c := by
  have h (a b c k : ℤ) : price (i+1) (j+1) θ (iPart a b c k (Mixed.listOfLabel l) (Mixed.listOfLabel r))=
      iWeight a b c*ratI l r i j θ a b c k :=
    i_native_price l r _ _ i j θ a b c k (marked_as_matching l r hl hr _)
  simp only [tripleBlock,price_append,h,iWeight,ratThree]
  push_cast
  have ha : -(b:ℚ) + -a = -((a:ℚ)+b) := by ring
  have hc : (a:ℚ) + -c=a-c := by ring
  have hb : -(c:ℚ) + -b= -((b:ℚ)+c) := by ring
  have hd : -(a:ℚ) + c = c-a := by ring
  rw [ha,hb,hc,hd]; ring

theorem price_pair (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r) (i j : ℕ) (θ : ℚ) (a b : ℤ) :
    price (i+1) (j+1) θ (pairBlock a b (Mixed.listOfLabel l) (Mixed.listOfLabel r))=ratPair l r i j θ a b := by
  have h (a b k : ℤ) : price (i+1) (j+1) θ (jPart a b k (Mixed.listOfLabel l) (Mixed.listOfLabel r))=
      jWeight a b*ratJ l r i j θ b a k := j_native_price l r _ _ i j θ a b k (marked_as_matching l r hl hr _)
  simp only [pairBlock,price_append,h,jWeight,ratPair]
  push_cast
  rw [show -(b:ℚ) + -a= -((a:ℚ)+b) by ring]; simp only [div_eq_mul_inv,inv_neg]; ring

private theorem three_list (ls rs : List ℕ) (i j : ℕ) (θ : ℚ) :
    price i j θ (sumI ls rs)=
    let g := fun a b c => price i j θ (tripleBlock a b c ls rs)
    g 2 5 9-g 1 5 9-g 2 4 9+g 1 4 9-g 2 5 8+g 1 5 8+g 2 4 8-g 1 4 8 := by
  change price i j θ (nodes.flatMap fun da => nodes.flatMap fun db => nodes.flatMap fun dc =>
      scale ((-1:ℚ)^(3-da-db-dc)) (tripleBlock (1+(da:ℤ)) (4+(db:ℤ)) (8+(dc:ℤ)) ls rs))=_
  simp only [nodes,List.flatMap_cons,List.flatMap_nil,List.append_nil,price_append,price_scale]
  norm_num <;> simp only [price_append,price_scale] <;> ring

private theorem pair_list (ls rs : List ℕ) (i j : ℕ) (θ : ℚ) :
    price i j θ (sumJ ls rs)=
    let g := fun a b => price i j θ (pairBlock a b ls rs)
    g 2 5-g 2 4-g 1 5+g 1 4 := by
  change price i j θ (nodes.flatMap fun da => nodes.flatMap fun db =>
      scale ((-1:ℚ)^(2-da-db)) (pairBlock (1+(da:ℤ)) (4+(db:ℤ)) ls rs))=_
  simp only [nodes,List.flatMap_cons,List.flatMap_nil,List.append_nil,price_append,price_scale]
  norm_num <;> simp only [price_append,price_scale] <;> ring

theorem rational_native (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r) (i j : ℕ) (θ : ℚ) :
    rationalGram l r i j θ=FortyBoxGram.gram (Mixed.listOfLabel l) (i+1) (Mixed.listOfLabel r) (j+1) θ := by
  change _=price (i+1) (j+1) θ (terms _ _)
  simp only [terms,price_append,price_transposed,three_list,pair_list,price_triple l r hl hr,
    price_triple r l hr hl,price_pair l r hl hr,rationalGram,ratFour,ratEight]
  norm_num <;> ring
end FortyBoxGram.Series
end
