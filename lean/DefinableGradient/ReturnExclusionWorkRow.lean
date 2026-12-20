module

public import DefinableGradient.ReturnExclusionWorkPay

/-! # The comparison rows and the inverse product metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

/-- Proposition 6.8 (prop:return, eq:return-rows). Use the last
coordinate a and the polar metric g, as in Setting 5.11. -/
def workRow {m : ℕ} (a : Point (m + 1) → ℝ) (g R : Point (m + 1) → Mat (m + 1))
    (F : Point (m + 1) × ℝ → ℝ) (i : Fin (m + 1)) (y : Point (m + 1)) (s : ℝ) :=
  a y * Lift.row R i y (toEuclideanLin (g y)⁻¹ (gradient (fun z ↦ F (z, s)) y)) /
    deriv (fun t ↦ F (y, t)) s

/-- Proposition 6.8 (prop:return, eq:return-rows). The rows of the
comparison problem use the very same functions without reindexing. -/
theorem workRow_eq (D : Bands.ComparisonData) :
    workRow D.L.a D.L.gbar D.R D.F = D.φ := rfl

/-- Proposition 6.8 (prop:return, eq:return-rows). Both coefficients
of the product-coordinate work estimate, on the specified domain. -/
theorem work_metric (C : Excursions.Data) (L : Field C) {O : Set (Point (C.m + 1))}
    (hO : O ⊆ C.polarDomain) :
    ∀ y ∈ O, L.a y = Lift.last y ∧
      (L.gbar y)⁻¹ = diskDiag (C.g (Lift.base y))⁻¹ (1 : Mat 1) := by
  intro y hy
  refine ⟨L.radius y (hO hy),?_⟩
  rw [Comparison.diagonal_eq C L (hO hy)]
  exact (Comparison.diagonal_pos (Bands.graph_metric_pos C.toNormal (hO hy).1)).2

#print axioms workRow
#print axioms workRow_eq
#print axioms work_metric


end DefinableGradient.Polar.Exclusion
