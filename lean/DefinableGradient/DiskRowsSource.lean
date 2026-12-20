module

public import DefinableGradient.DiskRowsPull
public import DefinableGradient.GraphLift

/-! # The unscaled physical residual -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskRows
open Matrix OMinimal Formula Minimum DiskMetric

variable (C : Anchored) {y : Point C.m}

/-- Lemma 3.17 (lem:disk-rows, eq:disk:field-source), the two blocks
of the scaled physical residual, after multiplying by −λ. -/
theorem field_source (hy : y ∈ C.W) (z : Point C.k) (c p : Point C.m) (Z q : Point C.k)
    (hp : toEuclideanLin (physical C y z) (concatenate c Z) = -concatenate p (C.a y • q))
    {L : ℝ} (h : ‖toEuclideanLin (scale C y * (physical C y z - baseline C y))
      (concatenate c Z)‖ ≤ L) :
    max ‖toEuclideanLin (C.G y) c + p‖ ‖C.a y • Z + q‖ ≤ C.a y * L := by
  have ha := C.width.2.1 y (C.baseW.1.1 hy)
  have hu : C.a y * (C.a y * C.a y)⁻¹ * C.a y = 1 := by field_simp
  have hd : ‖C.a y • (-toEuclideanLin (scale C y * (physical C y z - baseline C y))
      (concatenate c Z))‖ ≤ C.a y * L := by
    rw [norm_smul,norm_neg,Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left h ha.le
  rw [rectangular_action,← map_neg,map_sub,LinearMap.sub_apply,neg_sub,hp,
    sub_neg_eq_add,baseline,DiskMetric.diagonal,map_smul toEuclideanLin,LinearMap.smul_apply,
    Rotation.act_one,GraphLift.cat_add,scale,DiskMetric.diagonal,map_smul toEuclideanLin,
    map_smul toEuclideanLin,LinearMap.smul_apply,LinearMap.smul_apply,
    Rotation.act_one,Rotation.act_one] at hd
  have hc : ∀ (v : Point C.m) (w : Point C.k),
      C.a y • concatenate v w = concatenate (C.a y • v) (C.a y • w) := by
    intro v w
    exact ((unpack C.m C.k.val).symm.map_smul (C.a y) (v,w)).symm
  rw [hc,smul_inv_smul₀ ha.ne',pow_two (C.a y),mul_smul,← smul_add,
    smul_smul,smul_smul,hu,one_smul] at hd
  exact max_le ((Fourth.norm_first _ _).trans hd) ((chart_second_bound _ _).trans hd)

#print axioms field_source

end DefinableGradient.NormalChart.DiskRows
