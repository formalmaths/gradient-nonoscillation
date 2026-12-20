module

public import DefinableGradient.ReturnExclusionConnectionEntries

/-! # The product connection and the polar metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Connection

open InnerProductSpace Lift.Comparison

/-- Proposition 6.8 (prop:return, eq:return-connection).
The coordinate Koszul computation of 4.12 for a full product metric,
before splitting off its constant radial block. -/
theorem koszul {m : ℕ} {g : Point m → Mat m} {b : Point m} (hb : (g b).PosDef)
    (w c ξ : Point m) :
    let d := fderiv ℝ g b
    2 * ⟪ξ, toEuclideanLin (g b) (Lift.correction g b w c)⟫ =
      ⟪ξ, toEuclideanLin (d w) c⟫ + ⟪ξ, toEuclideanLin (d c) w⟫ -
        ⟪w, toEuclideanLin (d ξ) c⟫ := by
  intro d
  let q := (innerSL ℝ w).comp ((chartAction.comp d).flip c)
  let u := (toDual ℝ _).symm q
  have h : Lift.correction g b w c = toEuclideanLin (g b)⁻¹
      ((2 : ℝ)⁻¹ • (toEuclideanLin (d w) c + toEuclideanLin (d c) w - u)) := by
    unfold Lift.correction
    dsimp only
    congr 1
    ext i
    have he : u i = ⟪w, toEuclideanLin (d (EuclideanSpace.single i 1)) c⟫ := by
      unfold u
      rw [Rows.coordinates, EuclideanSpace.basisFun_apply]
      rfl
    change (toEuclideanLin (d w) c i + toEuclideanLin (d c) w i -
      ⟪w, toEuclideanLin (d (EuclideanSpace.single i 1)) c⟫) / 2 =
      (2 : ℝ)⁻¹ * (toEuclideanLin (d w) c i + toEuclideanLin (d c) w i - u i)
    rw [he]
    ring
  have hu : ⟪ξ, u⟫ = ⟪w, toEuclideanLin (d ξ) c⟫ := by
    unfold u
    rw [real_inner_comm, toDual_symm_apply]
    rfl
  have hd := isUnit_iff_ne_zero.mpr hb.det_pos.ne'
  rw [h, ← Rotation.act_mul, mul_nonsing_inv _ hd, Rotation.act_one, real_inner_smul_right,
    inner_sub_right, inner_add_right, hu]
  ring

variable (D : Lift.DataLift) {y : Point (D.m + 1)}
    {g : Point (D.m + 1) → Mat (D.m + 1)}

/-- Proposition 6.8 (prop:return, eq:return-connection).
The product identity for the dual covariant derivative of a row
continues to hold for the given representative of the polar metric. -/
theorem row_identity (hb : Lift.base y ∈ D.U)
    (he : g =ᶠ[𝓝 y] productMetric D) (R : Point (D.m + 1) → Mat (D.m + 1))
    (i : Fin (D.m + 1)) (v w : Point (D.m + 1)) :
    dualRow g R i y v w = Lift.dual D R i y v w := by
  have hp : (productMetric D y).PosDef :=
    (Comparison.diagonal_pos (Bands.graph_metric_pos D.toNormal hb)).1
  have hΓ : Lift.correction g y w v = Lift.pair
      (Lift.correction D.g (Lift.base y) (Lift.base w) (Lift.base v)) 0 := by
    have hh : Lift.correction g y w v = Lift.correction (productMetric D) y w v := by
      unfold Lift.correction
      rw [he.self_of_nhds, he.fderiv_eq]
    rw [hh]
    apply (product_koszul D hb w v _).mp
    exact koszul (g := productMetric D) hp w v
  unfold dualRow Lift.dual
  rw [hΓ]

/-- Proposition 6.8 (prop:return, eq:return-connection).
The unit condition for the full metric is the sum of the tangential
quadratic form and the square of the radial component in Lemma 4.12. -/
theorem row_unit (he : g y = productMetric D y) (w : Point (D.m + 1)) :
    ⟪w, toEuclideanLin (g y) w⟫ =
      ⟪Lift.base w, toEuclideanLin (D.g (Lift.base y)) (Lift.base w)⟫ + (Lift.last w)^2 := by
  have hw : Lift.pair (Lift.base w) (Lift.last w) = w := (splitHomeo D.m).apply_symm_apply _
  conv_lhs => rw [he, ← hw, productMetric, Lift.pair, DiskMetric.diagonal, Rotation.act_one,
    Barrier.inner_concat, real_inner_self_eq_norm_sq]
  change _ + ‖Barrier.scalarIsometry (Lift.last w)‖^2 = _
  rw [Barrier.scalarIsometry.norm_map, Real.norm_eq_abs, sq_abs]

#print axioms koszul
#print axioms row_identity
#print axioms row_unit

end DefinableGradient.Polar.Exclusion.Connection
