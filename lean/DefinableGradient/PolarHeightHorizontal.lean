module

public import DefinableGradient.PolarHeightFrame

/-! # Horizontal and vertical displacements of the exterior trajectory -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

/-- Theorem 4.8 (nri:polar). Horizontal position in the original coordinates. -/
def base (t : ℝ) := fstCoord C.m C.k.val (C.x t)

/-- Theorem 4.8 (nri:polar). Vertical position in the original coordinates. -/
def height (t : ℝ) := last C.m C.k.val (C.x t)

/-- Theorem 4.8 (nri:polar, eq:exterior-chart). Retain the given H. -/
theorem frame_bound (hy : y ∈ C.U) : ‖C.N y‖ ≤ C.H := by
  have hδ := (C.distance y hy).1.1
  have he : 0 ≤ C.δ y * (‖iteratedFDeriv ℝ 2 C.P y‖ + ‖fderiv ℝ C.N y‖) := by positivity
  linarith [C.chartBound y hy,norm_nonneg (C.g y),norm_nonneg (C.g y)⁻¹,
    norm_nonneg (fderiv ℝ C.P y)]

/-- Theorem 4.8 (nri:polar, eq:polar-horizontal). Split the physical
position into tangent and transverse displacements at B. -/
theorem horizontal (ht : t ∈ C.positiveTimes) :
    ‖base C t - C.B t‖ ≤ C.H * C.ρ t ∧
    height C t - C.h (C.B t) =
      toEuclideanLin (jacobian C.h (C.B t)) (base C t - C.B t) +
      C.ρ t • toEuclideanLin (transverse C (C.B t)) (C.ω t) := by
  have hi := (Comparison.chart_path C ht).2
  have hp := (C.coords t ht.1).1
  have ho : C.B t ∈ C.U := (C.tube.1 hp).1
  rw [C.expression _ hp] at hi
  have hc : concatenate (base C t - C.B t) (height C t - C.h (C.B t)) =
      toEuclideanLin (C.N (C.B t)) (C.n t) := by
    erw [← Fourth.cat_sub,show concatenate (base C t) (height C t) = C.x t from split_coords _,
      ← C.position.2 _ ho]
    exact sub_eq_of_eq_add' hi.symm
  constructor
  · calc
      _ ≤ ‖concatenate (base C t - C.B t) (height C t - C.h (C.B t))‖ := Fourth.norm_first _ _
      _ = ‖toEuclideanLin (C.N (C.B t)) (C.n t)‖ := congrArg norm hc
      _ ≤ ‖C.N (C.B t)‖ * ‖C.n t‖ := l2_opNorm_mulVec _ (C.n t).ofLp
      _ ≤ C.H * C.ρ t := by
        rw [(C.radii.2.2 t ht.1).2]
        exact mul_le_mul_of_nonneg_right (frame_bound C ho) (norm_nonneg _)
  erw [split_action (C.N (C.B t)) (C.n t)] at hc
  have heq := congrArg (unpack C.m C.k.val) hc
  rw [unpack_cat,unpack_cat,Prod.mk.injEq] at heq
  rw [← map_smul,(Comparison.direction C ht).2.1,heq.1,heq.2,transverse,
    map_sub,LinearMap.sub_apply,rectangular_action,add_sub_cancel]

#print axioms base
#print axioms height
#print axioms frame_bound
#print axioms horizontal

end DefinableGradient.Polar.Height
