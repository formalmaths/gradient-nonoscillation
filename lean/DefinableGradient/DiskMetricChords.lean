module

public import DefinableGradient.DiskMetricExpansion

/-! # The remaining two chord terms -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-rows), the two terms
from differentiating v in both factors of the quadratic product.
The identity in the last k coordinates contributes exactly Z. -/
theorem chord_rows (hy : y ∈ C.W) (hz : z ∈ C.D) (c : Point C.m) (Z : Point C.k) :
    let Y := jacobian (fun x ↦ v C (x, z)) y
    let H := jacobian (fun r ↦ v C (y, r)) z
    let Dw := fderiv ℝ (w C) (y, z) (c, Z)
    let d := toEuclideanLin (C.M (C.P y)) Dw
    let e := toEuclideanLin Y c + toEuclideanLin H Z
    toEuclideanLin Yᵀ (toEuclideanLin (A C y) e) =
      toEuclideanLin (jacobian (fun x ↦ w C (x, z)) y)ᵀ d ∧
    toEuclideanLin Hᵀ (toEuclideanLin (A C y) e) =
      Z + toEuclideanLin (jacobian (fun r ↦ w C (y, r)) z)ᵀ d := by
  intro Y H Dw d e
  have hn := (ProfileJet.lift_regular C).1.mem_nhds (show (y,z) ∈ C.W ×ˢ C.D from ⟨hy,hz⟩)
  have hd := ((lifted_regular C).2.contDiffAt hn).differentiableAt (by norm_num)
  have he : e = concatenate Dw Z := by
    simp only [e,Y,H,jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]
    rw [← direction hd]
    exact (v_derivatives C hy hz c Z).2.2
  rw [he,A,diagonal,Rotation.act_one]
  constructor
  · apply ext_inner_left ℝ
    intro b
    rw [pair_transpose,pair_transpose]
    simp only [Y,jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]
    rw [(v_derivatives C hy hz b 0).1,Barrier.inner_concat,inner_zero_left,add_zero]
  · apply ext_inner_left ℝ
    intro q
    rw [pair_transpose,inner_add_right,pair_transpose]
    simp only [H,jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]
    rw [(v_derivatives C hy hz 0 q).2.1,Barrier.inner_concat,add_comm]

#print axioms chord_rows

end DefinableGradient.NormalChart.DiskMetric
