module

public import DefinableGradient.DiskMetricChords

/-! # The normalized auxiliary rows of the metric -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-rows), the full
two-row identity with the distinct powers of a in 𝔏. -/
theorem auxiliary_rows (hy : y ∈ C.W) (hz : z ∈ C.D) (c : Point C.m) (Z : Point C.k) :
    let D := auxiliary C y z
    let Dw := fderiv ℝ (w C) (y, z) (c, Z)
    let d := toEuclideanLin (C.M (C.P y)) Dw
    toEuclideanLin (scale C y * (Dᵀ * A C y * D - baseline C y)) (concatenate c Z) =
      concatenate (toEuclideanLin ((2 : ℝ) • S C y z + R C y z + (R C y z)ᵀ) c +
        C.a y • toEuclideanLin (jacobian (fun x ↦ w C (x, z)) y)ᵀ d)
        (toEuclideanLin (jacobian (fun r ↦ w C (y, r)) z)ᵀ d) := by
  obtain ⟨hy',hz'⟩ := reverse_cross C hy hz
  have ht := expansion (C.a y) c Z (orthogonal C hy hz) (mixed C hy hz) hy'
    (perpendicular C hy hz) hz'
  obtain ⟨h₁,h₂⟩ := chord_rows C hy hz c Z
  dsimp only at ht ⊢
  rw [h₁,h₂] at ht
  rw [rectangular_action,map_sub,LinearMap.sub_apply,auxiliary,ht]
  exact normalize C (C.baseW.1.1 hy) c _ Z _

#print axioms auxiliary_rows

end DefinableGradient.NormalChart.DiskMetric
