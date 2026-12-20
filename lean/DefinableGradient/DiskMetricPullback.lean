module

public import DefinableGradient.DiskMetricLiftProduct

/-! # The product metric as the pullback at the chosen foot -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric), the rectangular diagonal with
DP in the first block and the identity in the second. -/
def graphBlock (u : Point C.m) :
    Matrix (Fin ((dim C.m C.k).val + C.k.val)) (Fin (C.m + C.k.val)) ℝ :=
  toEuclideanLin.symm
    (((unpack (dim C.m C.k).val C.k.val).symm.toContinuousLinearMap.comp
      (((fderiv ℝ C.P u).prodMap (ContinuousLinearMap.id ℝ (Point C.k))).comp
        (unpack C.m C.k.val).toContinuousLinearMap)).toLinearMap)

/-- Lemma 3.16 (lem:disk-metric), action of the rectangular diagonal. -/
theorem graphBlock_apply (u c : Point C.m) (Z : Point C.k) :
    toEuclideanLin (graphBlock C u) (concatenate c Z) =
      concatenate (fderiv ℝ C.P u c) Z := by
  rw [graphBlock,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.coe_coe,unpack_cat]
  rfl

/-- Lemma 3.16 (lem:disk-metric, eq:disk:pull), factor 𝔇 through Dθ. -/
theorem factor_auxiliary (hy : y ∈ C.W) (hz : z ∈ C.D) :
    auxiliary C y z = graphBlock C (C.b (y, z)) * T C y z := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  obtain ⟨⟨c,Z⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective x
  change toEuclideanLin _ (concatenate c Z) = toEuclideanLin _ (concatenate c Z)
  rw [rectangular_action,T_action C hy hz,graphBlock_apply,auxiliary_action C hy hz]

/-- Lemma 3.16 (lem:disk-metric, eq:disk:pull), pullback of the
block diagonal at a graph point. -/
theorem graph_gram {u} (hu : u ∈ C.U) :
    (graphBlock C u)ᵀ * A C u * graphBlock C u = diskDiag (C.g u) (1 : Mat C.k) := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro t
  obtain ⟨⟨c,Z⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective x
  obtain ⟨⟨b,V⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective t
  change ⟪concatenate b V,toEuclideanLin _ (concatenate c Z)⟫ =
    ⟪concatenate b V,toEuclideanLin _ (concatenate c Z)⟫
  rw [← frame_gram_form,graphBlock_apply,graphBlock_apply,A,diagonal,diagonal,
    Barrier.inner_concat,Barrier.inner_concat,C.metric u hu,← frame_gram_form,
    jacobian,LinearEquiv.apply_symm_apply]
  rfl

/-- Lemma 3.16 (lem:disk-metric, it:disk:product), the matrix 𝔅. -/
def B (y : Point C.m) (z : Point C.k) :=
  (T C y z)ᵀ * diskDiag (C.g (C.b (y, z))) (1 : Mat C.k) * T C y z

/-- Lemma 3.16 (lem:disk-metric, eq:disk:product), expression for
𝔅 with the metric evaluated at the foot. -/
theorem product_pullback (hy : y ∈ C.W) (hz : z ∈ C.D) :
    B C y z = (auxiliary C y z)ᵀ * A C (C.b (y, z)) * auxiliary C y z := by
  have hu := C.foot.2.1 (show (y, z) ∈ C.W ×ˢ C.D from ⟨hy,hz⟩)
  rw [B,← graph_gram C hu,factor_auxiliary C hy hz,transpose_mul]
  simp only [Matrix.mul_assoc]

#print axioms graphBlock
#print axioms graphBlock_apply
#print axioms factor_auxiliary
#print axioms graph_gram
#print axioms B
#print axioms product_pullback

end DefinableGradient.NormalChart.DiskMetric
