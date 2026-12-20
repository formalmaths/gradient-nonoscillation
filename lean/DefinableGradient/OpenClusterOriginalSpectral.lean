module

public import DefinableGradient.ClusterEnergy
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-! # Eigenvalue bounds for the local metric of the clocked flow -/

@[expose] public section
noncomputable section
open Set Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cluster

variable {n : ℕ} {A : Mat n} {K : ℝ}

/-- Lemma 7.2 (lem:open-cluster, eq:cluster-angle).
Apply the norm bounds for the metric and its inverse to each unit
eigenvector. In particular the inverse bound gives 1 ≤ Kμ. -/
theorem metric_spectrum (hA : A.PosDef) (hb : ‖A‖ + ‖A⁻¹‖ ≤ K) (i : Fin n) :
    let μ := hA.1.eigenvalues i
    0 < μ ∧ μ ≤ K ∧ 1 ≤ K * μ := by
  intro μ
  let V := hA.1.eigenvectorBasis
  have hp : 0 < μ := hA.eigenvalues_pos i
  have hv : toEuclideanLin A (V i) = μ • V i :=
    congrArg (WithLp.toLp 2) (hA.1.mulVec_eigenvectorBasis i)
  have hd : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hnorm : ‖toEuclideanLin A (V i)‖ = μ := by
    rw [hv, norm_smul, Real.norm_of_nonneg hp.le, V.orthonormal.1 i, mul_one]
  have hu := (toEuclideanLin A).toContinuousLinearMap.le_opNorm (V i)
  have hl := (toEuclideanLin A⁻¹).toContinuousLinearMap.le_opNorm (toEuclideanLin A (V i))
  change ‖toEuclideanLin A (V i)‖ ≤ ‖A‖ * ‖V i‖ at hu
  change ‖toEuclideanLin A⁻¹ (toEuclideanLin A (V i))‖ ≤
    ‖A⁻¹‖ * ‖toEuclideanLin A (V i)‖ at hl
  rw [hnorm, V.orthonormal.1 i, mul_one] at hu
  rw [← Rotation.act_mul, nonsing_inv_mul _ hd, Rotation.act_one,
    V.orthonormal.1 i, hnorm] at hl
  exact ⟨hp, hu.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hb),
    hl.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hb) hp.le)⟩

#print axioms metric_spectrum

/-- Lemma 7.2 (lem:open-cluster, eq:cluster-angle).
Expand both squared norms and the metric quadratic form in an
orthonormal eigenbasis, then sum the two eigenvalue inequalities. -/
theorem metric_spectral_bounds (hA : A.PosDef) (hK : 0 < K) (hb : ‖A‖ + ‖A⁻¹‖ ≤ K)
    (w : Point n) :
    ‖toEuclideanLin A w‖ ≤ K * ‖w‖ ∧ ‖w‖ ^ 2 ≤ K * ⟪w, toEuclideanLin A w⟫ := by
  let V := hA.1.eigenvectorBasis
  have he (i : Fin n) :
      ⟪V i, toEuclideanLin A w⟫ = hA.1.eigenvalues i * ⟪V i, w⟫ := by
    have hv : toEuclideanLin A (V i) = hA.1.eigenvalues i • V i :=
      congrArg (WithLp.toLp 2) (hA.1.mulVec_eigenvectorBasis i)
    rw [← real_inner_smul_left, ← hv, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, hA.isHermitian.eq]
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK.le (norm_nonneg _)), mul_pow,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← V.sum_inner_mul_inner, ← V.sum_inner_mul_inner w, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hp, hu, _⟩ := metric_spectrum hA hb i
    rw [real_inner_comm (V i) (toEuclideanLin A w), he, real_inner_comm (V i) w,
      ← sq, mul_pow, ← sq]
    exact mul_le_mul_of_nonneg_right (sq_le_sq₀ hp.le hK.le |>.mpr hu) (sq_nonneg _)
  · rw [← real_inner_self_eq_norm_sq, ← V.sum_inner_mul_inner,
      ← V.sum_inner_mul_inner w (toEuclideanLin A w), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := (metric_spectrum hA hb i).2.2
    rw [he, real_inner_comm w (V i)]
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg ⟪w, V i⟫)]

#print axioms metric_spectral_bounds

/-- Lemma 7.2 (lem:open-cluster, eq:cluster-angle).
Insert the spectral bounds in the two dissipation identities.
The factor is K² and the metric bound is needed only at θ(t). -/
theorem angle_original {U : Set (Point n)} {F : Point n → ℝ} {M : Point n → Mat n}
    {ρ : ℝ → ℝ} {θ : ℝ → Point n} {J : Set ℝ}
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 F U) (hm : MetricValues U M)
    (h : OpenClockFlow J U F M ρ θ) {t : ℝ} (hK : 0 < K) (ht : t ∈ J)
    (hb : ‖M (θ t)‖ + ‖(M (θ t))⁻¹‖ ≤ K) :
    ‖gradient (H F) (θ t)‖ * ‖deriv θ t‖ ≤ K * q F θ ρ t * ‖deriv θ t‖ ^ 2 ∧
    K * q F θ ρ t * ‖deriv θ t‖ ^ 2 ≤ K ^ 2 * (-deriv (gap F θ J) t) := by
  have hq := q_pos h ht
  have hp := (hm _ (h.2.2.2.2.2.2.1 ht)).2
  obtain ⟨hu, hl⟩ := metric_spectral_bounds hp hK hb (deriv θ t)
  constructor
  · rw [signed_gradient ho hf hm h ht, norm_smul, norm_neg, Real.norm_of_nonneg hq.le]
    calc
      _ ≤ q F θ ρ t * (K * ‖deriv θ t‖) * ‖deriv θ t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hq.le) (norm_nonneg _)
      _ = _ := by ring
  · rw [(loss ho hf hm h ht).1]
    exact (mul_le_mul_of_nonneg_left hl (mul_pos hK hq).le).trans_eq (by ring)

#print axioms angle_original

end DefinableGradient.Cluster
