module

public import DefinableGradient.ComparisonWindow

/-! # The spectral estimate for the block metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace Sample
variable (C : DataLift) {b c w : Point C.m} {y z v : Point (C.m + 1)}
    {G : Set (Point C.m)} {Λ : ℝ}
    {E : Point C.m → Mat (C.m + 1)} {L : Point (C.m + 1) → Mat (C.m + 1)}
    {j : Fin (C.m + 1)}

/-- Lemma 4.12 (nri:rows). Use the eigenbasis of the positive definite metric.
The inverse norm gives 1 ≤ Λμ for every eigenvalue μ. -/
theorem spectral (hb : b ∈ C.U) (hi : ‖(C.g b)⁻¹‖ ≤ Λ) (w : Point C.m) :
    ‖w‖^2 ≤ Λ * ⟪w,toEuclideanLin (C.g b) w⟫ := by
  have hg := Bands.graph_metric_pos C.toNormal hb
  have ht : (C.g b)ᵀ = C.g b := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hg.isHermitian.eq
  let V := hg.1.eigenvectorBasis
  rw [← real_inner_self_eq_norm_sq,← V.sum_inner_mul_inner,
    ← V.sum_inner_mul_inner w (toEuclideanLin (C.g b) w),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let μ := hg.1.eigenvalues i
  have hp : 0 < μ := hg.eigenvalues_pos i
  have hv : toEuclideanLin (C.g b) (V i) = μ • V i :=
    congrArg (WithLp.toLp 2) (hg.1.mulVec_eigenvectorBasis i)
  have hd : IsUnit (C.g b).det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hu : 1 ≤ Λ * μ := by
    have h : ‖toEuclideanLin (C.g b)⁻¹ (toEuclideanLin (C.g b) (V i))‖ ≤
        Λ * ‖toEuclideanLin (C.g b) (V i)‖ := Freezing.action hi _
    rw [← Rotation.act_mul,nonsing_inv_mul _ hd,Rotation.act_one,hv,norm_smul,
      Real.norm_of_nonneg hp.le,V.orthonormal.1 i,mul_one] at h
    exact h
  have he := DiskMetric.pair_transpose (C.g b) (V i) w
  rw [ht,hv,real_inner_smul_left] at he
  rw [he,real_inner_comm w (V i)]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg ⟪w,V i⟫)]

/-- Lemma 4.12 (nri:rows, nri:stable). The block metric ball is contained
in the Euclidean ball of radius √Λ. -/
theorem unit (hb : b ∈ C.U) (hi : ‖(C.g b)⁻¹‖ ≤ Λ) (hΛ : 1 ≤ Λ)
    (hz : ⟪base z, toEuclideanLin (C.g b) (base z)⟫ + (Lift.last z) ^ 2 ≤ 1) :
    ‖base z‖ ≤ ‖z‖ ∧ ‖z‖ ≤ Real.sqrt Λ := by
  have hp := zero_le_one.trans hΛ
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),split_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [Real.le_sqrt (norm_nonneg _) hp,split_sq]
  linarith only [spectral C hb hi (base z),mul_le_mul_of_nonneg_left hz hp,
    mul_le_mul_of_nonneg_right hΛ (sq_nonneg (Lift.last z))]

#print axioms spectral
#print axioms unit

end DefinableGradient.Lift.Comparison
