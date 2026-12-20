module

public import DefinableGradient.DiskMetricChange

/-! # Estimating the symmetric Hessian combination -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-normalized), the action of
𝔖 using the transpose of the directional derivative of DP. -/
theorem S_apply (hy : y ∈ C.U) (c : Point C.m) :
    let T := toEuclideanLin.symm (fderiv ℝ (fderiv ℝ C.P) y c).toLinearMap
    toEuclideanLin (S C y z) c = gamma C (y, z) • fderiv ℝ (gradient C.a) y c -
      toEuclideanLin Tᵀ (chartAction (C.M (C.P y)) (w C (y, z))) := by
  dsimp only
  apply ext_inner_left ℝ
  intro b
  rw [S_pair C hy,inner_sub_right,real_inner_smul_right,pair_transpose,
    LinearEquiv.apply_symm_apply]
  rfl

/-- Lemma 3.16 (lem:disk-metric), Euclidean operator bound for the
transpose of a rectangular derivative. -/
theorem transpose_bound {m d : ℕ} (T : Matrix (Fin d) (Fin m) ℝ) (x : Point d) :
    ‖toEuclideanLin Tᵀ x‖ ≤ ‖T‖ * ‖x‖ := by
  have h := chart_action_bound Tᵀ x
  rwa [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at h

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-normalized), bound
the symmetric part by the two directional Hessian norms. -/
theorem S_bound (hy : y ∈ C.U) (c : Point C.m) {K : ℝ} (hg : |gamma C (y, z)| ≤ K)
    (hm : ‖C.M (C.P y)‖ ≤ K) (hw : ‖w C (y, z)‖ ≤ 1) :
    ‖toEuclideanLin (S C y z) c‖ ≤ K *
      (‖fderiv ℝ (fderiv ℝ C.P) y c‖ + ‖fderiv ℝ (gradient C.a) y c‖) := by
  have hk := (norm_nonneg _).trans hm
  have hp := (Freezing.action hm (w C (y, z))).trans (mul_le_of_le_one_right hk hw)
  let T := toEuclideanLin.symm (fderiv ℝ (fderiv ℝ C.P) y c).toLinearMap
  have ht : ‖T‖ = ‖fderiv ℝ (fderiv ℝ C.P) y c‖ := by
    rw [l2_opNorm_def]
    change ‖(toEuclideanLin T).toContinuousLinearMap‖ = _
    unfold T
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [S_apply C hy,mul_add,add_comm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((transpose_bound T _).trans ?_))
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
  · rw [ht,mul_comm K]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

#print axioms S_apply
#print axioms transpose_bound
#print axioms S_bound

end DefinableGradient.NormalChart.DiskMetric
