module

public import DefinableGradient.CapSquareDerivative

/-! # The comparison square and the rate cancellation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Square
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s S : ℝ}
  {z w : Point D.C.k} {v : Point (D.C.m + 1)}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val


/-- Lemma 5.12 (lem:cap-square, eq:cap-square). Expand twice J′
using symmetry of the metric and compare the costs. -/
theorem twice (hy : y ∈ D.B) (hm : D.cost y v w ≤ D.mass y z)
    (he : S ^ 2 = ⟪D.vec y z - v, toEuclideanLin (D.L.gbar y) (D.vec y z - v)⟫ +
      D.L.a y ^ (-2 : ℤ) * (‖D.L.p (y, z)‖ ^ 2 + ‖w‖ ^ 2)) :
    S ^ 2 ≤ 2 * (⟪D.vec y z - v, toEuclideanLin (D.L.gbar y) (D.vec y z)⟫ +
      D.L.a y ^ (-2 : ℤ) * ‖D.L.p (y, z)‖ ^ 2) := by
  have hu := (domain D hy).2.1
  have ht := ((Comparison.metric_bounds D.C D.L).1 _ hu).1
  have h := DiskMetric.pair_transpose (D.L.gbar y) (D.vec y z) v
  rw [← ht,real_inner_comm v _] at h
  have hj : 2 * (⟪D.vec y z - v, toEuclideanLin (D.L.gbar y) (D.vec y z)⟫ +
      D.L.a y ^ (-2 : ℤ) * ‖D.L.p (y, z)‖ ^ 2) =
      S ^ 2 + D.mass y z - D.cost y v w := by
    rw [he,CapData.mass,CapData.cost,CapData.cost,map_sub,inner_sub_right,
      inner_sub_left,inner_sub_left,h]
    ring
  rw [hj]
  linarith only [hm]

/-- Lemma 5.12 (lem:cap-square, eq:cap-cancel).
Insert both velocity errors in the difference of the rates. -/
theorem cancel (hy : y ∈ D.B) (hz : z ∈ D.cap ∩ D.dirs y)
    (v : Point μ) (w : Point κ₀) (R : Matrix (Fin κ₀) (Fin μ) ℝ) :
    D.rate y z - (⟪v, toEuclideanLin (D.L.gbar y) (D.L.Y (y, z))⟫ +
      ⟪w, toEuclideanLin R (D.L.Y (y, z))⟫) =
    -(⟪D.vec y z - v, toEuclideanLin (D.L.gbar y) (D.vec y z)⟫ +
      D.L.a y ^ (-2 : ℤ) * ‖D.L.p (y, z)‖ ^ 2) +
    ⟪D.vec y z - v, toEuclideanLin (D.L.gbar y) (D.L.ePar (y, z))⟫ +
    (D.L.a y)⁻¹ * ⟪D.L.p (y, z), D.L.ePerp (y, z)⟫ -
    ⟪w, toEuclideanLin R (D.L.Y (y, z))⟫ := by
  obtain ⟨_,hu,_,ht⟩ := domain D hy
  have he : D.L.Y (y,z) = - D.vec y z + D.L.ePar (y,z) := (D.L.errors _ hz.2).1
  have hz' : D.L.Z (y,z) = (D.L.a y)⁻¹ •
      (-(D.L.a y)⁻¹ • D.L.p (y,z) + D.L.ePerp (y,z)) := by
    rw [← (D.L.errors _ hz.2).2, inv_smul_smul₀ ht.ne']
  rw [Sections.rate,← Control.covector D.toSections hu,he,hz',map_add,map_neg,
    inner_add_right,inner_add_right,inner_neg_right,inner_neg_right,
    real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_left,_root_.zpow_neg,zpow_ofNat,
    ← inv_pow]
  ring

#print axioms twice
#print axioms cancel

end DefinableGradient.Bands.Square
