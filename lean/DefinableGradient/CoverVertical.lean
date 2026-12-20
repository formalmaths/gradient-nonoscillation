module

public import DefinableGradient.GraphStatements

/-! # Local inverse bound for the vertical projection -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open OMinimal

/-- Lemma 2.37 (pre:cover), the inverse projection estimate in a neighborhood
of one point, with no assumption on the size of the neighborhood. -/
def LocalVertical {m : ℕ} (A : Set (Point (m + 1))) (K : ℝ) (z : Point (m + 1)) : Prop :=
  ∀ᶠ w in 𝓝[A] z, ‖w - z‖ ≤ K * ‖fstCoord m 1 (w - z)‖

#print axioms LocalVertical

end DefinableGradient.Cover

