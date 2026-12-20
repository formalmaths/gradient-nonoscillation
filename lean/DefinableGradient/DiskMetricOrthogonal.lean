module

public import DefinableGradient.DiskMetricIdentity

/-! # The exact Gram identity before differentiating -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:orthogonal), expand the
two rank-one terms in 𝒬ᵀ𝒜𝒬. Their mixed coefficients are both γ. -/
theorem orthogonal (hy : y ∈ C.W) (hz : z ∈ C.D) :
    (Q C y z)ᵀ * A C y * Q C y z = C.G y := by
  let J := jacobian C.P y
  let p := gradient C.a y
  let F := fun b ↦ concatenate (toEuclideanLin J b) (0 : Point C.k)
  have hu := C.baseW.1.1 hy
  have h₁ (b c : Point C.m) :
      ⟪F b,toEuclideanLin (A C y) (F c)⟫ = ⟪b,toEuclideanLin (C.g y) c⟫ := by
    rw [C.metric y hu,← frame_gram_form,A]
    unfold F
    rw [diagonal,Barrier.inner_concat,inner_zero_left,add_zero]
  have h₂ (b : Point C.m) :
      ⟪F b,toEuclideanLin (A C y) (v C (y,z))⟫ = gamma C (y,z) * ⟪p,b⟫ := by
    unfold F
    rw [v,A,diagonal,Barrier.inner_concat,inner_zero_left,add_zero]
    exact cross C hy hz b
  have h₃ (c : Point C.m) :
      ⟪v C (y,z),toEuclideanLin (A C y) (F c)⟫ = gamma C (y,z) * ⟪p,c⟫ := by
    unfold F
    rw [v,A,diagonal,Barrier.inner_concat,map_zero,inner_zero_right,add_zero]
    exact (Freezing.symmetric C.toNormal hu _ _).trans (cross C hy hz c)
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro c
  apply ext_inner_left ℝ
  intro b
  rw [← frame_gram_form,Q_apply,Q_apply,C.metricG y hu,map_add toEuclideanLin,LinearMap.add_apply]
  have ht : toEuclideanLin (vecMulVec p.ofLp p.ofLp) c = ⟪p,c⟫ • p := Foot.tensor_action _ _ _
  change ⟪F b + ⟪p,b⟫ • v C (y,z),toEuclideanLin (A C y) (F c + ⟪p,c⟫ • v C (y,z))⟫ =
    ⟪b,toEuclideanLin (C.g y) c + toEuclideanLin (vecMulVec p.ofLp p.ofLp) c⟫
  rw [ht,map_add,map_smul,inner_add_left,real_inner_smul_left,inner_add_right,inner_add_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    h₁,h₂,h₃,energy C hy hz,real_inner_comm b p]
  ring

#print axioms orthogonal

end DefinableGradient.NormalChart.DiskMetric
