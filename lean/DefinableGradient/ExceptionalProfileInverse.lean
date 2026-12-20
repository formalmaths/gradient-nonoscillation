module

public import DefinableGradient.VerticalLiftOriginal
public import DefinableGradient.FrameTransverse
public import DefinableGradient.DiskMetricBlocksAction
public import DefinableGradient.FreezeUniform
public import DefinableGradient.FrameFactors
public import DefinableGradient.Exceptional

/-! # The left inverse for the vertical profile matrix -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

variable (C : Width)

/-- Lemma 3.35 (nri:r3:good, eq:s3-left-inverse), the constant
vertical inclusion E. -/
def inclusion : Matrix (Fin (dim C.m C.k)) (Fin C.k) ℝ :=
  (columns (0 : Matrix (Fin C.k) (Fin C.m) ℝ) (1 : Mat C.k))ᵀ

/-- Lemma 3.35 (nri:r3:good, eq:s3-left-inverse), action of E. -/
theorem inclusion_apply (w : Point C.k) :
    toEuclideanLin (inclusion C) w = concatenate (0 : Point C.m) w := by
  have hh := DiskMetric.transpose_columns (0 : Matrix (Fin C.k) (Fin C.m) ℝ) (1 : Mat C.k) w
  rw [transpose_zero,transpose_one,map_zero,LinearMap.zero_apply,Rotation.act_one] at hh
  exact hh

/-- Lemma 3.35 (nri:r3:good, eq:s3-left-inverse), differentiate the
graph equality on the given open U. -/
theorem tangent {y} (hy : y ∈ C.U) (v : Point C.m) :
    toEuclideanLin (jacobian C.P y) v =
      concatenate v (toEuclideanLin (jacobian C.h y) v) := by
  have hh := ((C.graph.1.contDiffAt (C.base.1.mem_nhds hy)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hd := (unpack C.m C.k.val).symm.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk hh)
  let P : Point C.m → Point (C.m + C.k.val) := C.P
  have he := hd.congr_of_eventuallyEq (f₁ := P) (by
    filter_upwards [C.base.1.mem_nhds hy] with x hx
    exact C.position.2 x hx)
  rw [jacobian,jacobian,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun he.fderiv v

/-- Lemma 3.35 (nri:r3:good, eq:s3-left-inverse). Subtract E F
from N to obtain a tangent matrix and use both frame identities. -/
theorem left_inverse {y} (hy : y ∈ C.U) :
    C.N y - inclusion C * vertical C y =
      jacobian C.P y * upper C.m C.k.val (C.N y) ∧
    (C.N y)ᵀ * C.M (C.P y) * inclusion C * vertical C y = 1 := by
  have he : C.N y - jacobian C.P y * upper C.m C.k.val (C.N y) =
      inclusion C * vertical C y := by
    apply Matrix.toEuclideanLin.injective
    ext1 v
    change toEuclideanLin (C.N y - _) v = toEuclideanLin (inclusion C *
      (lower C.m C.k.val (C.N y) - jacobian C.h y * upper C.m C.k.val (C.N y))) v
    rw [map_sub,LinearMap.sub_apply,rectangular_action,rectangular_action,inclusion_apply,
      tangent C hy,map_sub,LinearMap.sub_apply,rectangular_action]
    erw [split_action (C.N y) v,Fourth.cat_sub,sub_self]
  obtain ⟨h₁,h₂⟩ := C.normalFrame _ hy
  refine ⟨by rw [← he,sub_sub_cancel],?_⟩
  rw [Matrix.mul_assoc _ (inclusion C),← he,Matrix.mul_sub,← Matrix.mul_assoc,h₁,
    Matrix.zero_mul,sub_zero,h₂]

#print axioms inclusion
#print axioms inclusion_apply
#print axioms tangent
#print axioms left_inverse

end DefinableGradient.NormalChart.ExceptionalProfile
