module

public import DefinableGradient.FootCramer

/-! # The two induced metrics in the disk equation -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) {y : Point C.m}

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:coeff), the first coordinate
block of DP is the identity. -/
theorem position_lower (hy : y ∈ C.U) (b : Point C.m) :
    ‖b‖ ≤ ‖toEuclideanLin (jacobian C.P y) b‖ := by
  have hp := ((graph_regular C).1.contDiffAt (C.base.1.mem_nhds hy)).differentiableAt (by norm_num)
  have hh := (C.smoothH.contDiffAt (C.base.1.mem_nhds hy)).differentiableAt (by norm_num)
  let L : Point C.m × Point C.k →L[ℝ] Point (dim C.m C.k) :=
    (unpack C.m C.k.val).symm.toContinuousLinearMap
  have he := ((L.hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk hh.hasFDerivAt)).congr_of_eventuallyEq (f₁ := C.P) (by
      filter_upwards [C.base.1.mem_nhds hy] with x hx
      exact C.position.2 _ hx)).unique hp.hasFDerivAt
  rw [jacobian,LinearEquiv.apply_symm_apply]
  change ‖b‖ ≤ ‖fderiv ℝ C.P y b‖
  rw [← he]
  exact Fourth.norm_first b (fderiv ℝ C.h y b)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:coeff), the added tensor
has nonnegative quadratic form and norm at most one when ‖Da‖ ≤ 1. -/
theorem metric_increment (hy : y ∈ C.U) (ha : ‖fderiv ℝ C.a y‖ ≤ 1) :
    ‖C.G y‖ ≤ ‖C.g y‖ + 1 ∧
    ∀ b : Point C.m, ⟪b, toEuclideanLin (C.g y) b⟫ ≤ ⟪b, toEuclideanLin (C.G y) b⟫ := by
  rw [C.metricG y hy]
  constructor
  · refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    erw [Exterior.outer_norm (n := ⟨C.m,C.positiveDim⟩) (gradient C.a y) (gradient C.a y)]
    have hg : ‖gradient C.a y‖ ≤ 1 := by
      rw [gradient,LinearIsometryEquiv.norm_map]
      exact ha
    exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans hg
  · intro b
    let a := gradient C.a y
    have hd : dotProduct a.ofLp b.ofLp = ⟪a, b⟫ := by
      rw [PiLp.inner_apply]
      simp only [dotProduct,Real.inner_apply]
    have he : toEuclideanLin (vecMulVec a.ofLp a.ofLp) b = ⟪a, b⟫ • a := by
      apply PiLp.ext
      intro i
      change (vecMulVec a.ofLp a.ofLp *ᵥ b.ofLp) i = _
      rw [vecMulVec_mulVec,hd]
      exact mul_comm _ _
    rw [map_add,LinearMap.add_apply,inner_add_right,he,real_inner_smul_right,
      real_inner_comm a b]
    exact le_add_of_nonneg_right (mul_self_nonneg _)

#print axioms position_lower
#print axioms metric_increment

end DefinableGradient.NormalChart.Foot
