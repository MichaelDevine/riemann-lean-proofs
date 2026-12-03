/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Four fixed directions for the complete symmetrized gamma part of the detector Gram. -/
import GramGammaFourNodes
open Filter Topology Complex BHB.MTP
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

theorem finite_four (l r : Label) (i j : ℕ) (θ T : ℝ) :
    atoms l r i j θ T bracket = four (fun a b => atoms l r i j θ T (atomJ a b)) := by
  let A := atomMap l r i j θ T
  have e : bracket = atomJ 2 5 - atomJ 2 4 - atomJ 1 5 + atomJ 1 4 := by
    funext x y
    exact (bracket_nodes x y).symm
  change A bracket = four (fun a b => A (atomJ a b))
  rw [e]
  simp only [four,map_sub,map_add]

theorem atoms_swap (l r : Label) (i j : ℕ) (θ T : ℝ) :
    atoms l r i j θ T bracket = atoms r l j i θ T bracket := by
  unfold atoms
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp only [gammaMass,gammaX,gammaY,BHB.M2.aOf,BHB.M2.qOf,Nat.gcd_comm v u,bracket]
  push_cast
  ring

theorem gamma_nodes (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) :
    (gammaUnit l r i j θ (1/200)+gammaUnit r l j i θ (1/200))/2 =
      four (nodeJ l r i j θ) := by
  let n := fun a b => node_limit rh l r hl hr i j hθ ht a b
  have hh : Tendsto (fun T => four (fun a b => atoms l r i j θ T (atomJ a b))) atTop
       (𝓝 (four (nodeJ l r i j θ))) := by
    apply ((((n 2 5 (by norm_num) (by norm_num) (by norm_num)).sub (n 2 4 (by norm_num) (by norm_num) (by norm_num))).sub
      (n 1 5 (by norm_num) (by norm_num) (by norm_num))).add (n 1 4 (by norm_num) (by norm_num) (by norm_num)))
  have hp := bracket_limit rh l r hl hr i j hθ ht
  have hq := bracket_limit rh r l hr hl j i hθ ht
  have x := tendsto_nhds_unique (hp.congr' (Eventually.of_forall (finite_four l r i j θ))) hh
  have y := tendsto_nhds_unique (hp.congr' (Eventually.of_forall (atoms_swap l r i j θ))) hq
  rw [←y,←x]
  ring

#print axioms gamma_nodes
end FortyBoxGram.Physical
end
