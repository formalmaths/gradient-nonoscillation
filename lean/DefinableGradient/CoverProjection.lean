module

public import DefinableGradient.GraphStatements

/-! # Covers by pieces with Lipschitz inverse projections -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover), the finite family before the graph extraction.
Each definable piece has a Lipschitz inverse to a rotated coordinate projection. -/
def ProjectionPieces (S : OMinimal) {n j : ℕ} (hj : j < n) (E : Set (Point n)) : Prop :=
  ∃ P : Set (Set (Point n)), P.Finite ∧ (∀ t ∈ E, ∃ W ∈ P, t ∈ W) ∧
    ∀ W ∈ P, S.DefSet W ∧ ∃ (U : Point n ≃ₗᵢ[ℝ] Point n) (L : ℝ), 0 ≤ L ∧
      ∀ x ∈ W, ∀ y ∈ W,
        ‖x - y‖ ≤ L * ‖toLp 2 (fun i : Fin j ↦ (U (x - y)) (i.castLE hj.le))‖

#print axioms ProjectionPieces

end DefinableGradient.Cover

