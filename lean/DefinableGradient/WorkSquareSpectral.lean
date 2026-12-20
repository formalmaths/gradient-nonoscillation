module

public import DefinableGradient.WorkSquareMinimum

/-! # Both metric estimates by the spectral theorem -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkSquare
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {z : Point C.m × Point C.k} {E : ℝ}

/-- Lemma 3.28 (lem:work-square), diagonalize the positive inverse
metric M. Each eigenvalue satisfies μ² ≤ Λ μ. -/
theorem spectral_upper {y} (hy : y ∈ C.U) (u : Point C.m) :
    ‖toEuclideanLin (C.G y)⁻¹ u‖^2 ≤ C.Λ * ⟪u,toEuclideanLin (C.G y)⁻¹ u⟫ := by
  let M := (C.G y)⁻¹
  obtain ⟨hT,hG⟩ := C.metric.2.2.1 _ hy
  have hM : M.PosDef := hG.inv
  have hΛ := (max_le_iff.mp (C.metric.2.2.2 y hy)).2
  let V := hM.1.eigenvectorBasis
  rw [← real_inner_self_eq_norm_sq,← V.sum_inner_mul_inner,← V.sum_inner_mul_inner u,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let μ := hM.1.eigenvalues i
  have hm : 0 < μ := hM.eigenvalues_pos i
  have hv : toEuclideanLin M (V i) = μ • V i :=
    congrArg (WithLp.toLp 2) (hM.1.mulVec_eigenvectorBasis i)
  have hu : μ ≤ C.Λ := by
    have h : ‖toEuclideanLin M (V i)‖ ≤ C.Λ * ‖V i‖ := Freezing.action hΛ _
    rw [hv,norm_smul,Real.norm_of_nonneg hm.le,V.orthonormal.1 i,mul_one,mul_one] at h
    exact h
  have he := DiskMetric.pair_transpose M (V i) u
  have hs : Mᵀ = M := by unfold M; rw [transpose_nonsing_inv,← hT]
  rw [hs,hv,real_inner_smul_left] at he
  rw [real_inner_comm (V i) (toEuclideanLin M u),he,real_inner_comm (V i) u]
  linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg hm.le (sq_nonneg ⟪V i,u⟫))]

/-- Lemma 3.28 (lem:work-square, eq:work-error), the four norms
controlled by the nonnegative square root s. -/
theorem bounds (hz : z ∈ C.visits C.V) (he : E = C.H z) :
    ‖C.b z‖ ≤ Real.sqrt C.Λ * C.sq z ∧
    ‖toEuclideanLin (C.G z.1)⁻¹ (C.b z)‖ ≤ Real.sqrt C.Λ * C.sq z ∧
    ‖C.A z‖ ≤ C.sq z ∧ ‖C.Astar (z.1, E)‖ ≤ C.sq z := by
  have hy := (actual C hz he).2.2.1
  obtain ⟨hs,_,h,_⟩ := C.square _ hz _ he
  have hl := Choice.spectral C.toLevel hy (C.b z)
  have hΛ := zero_lt_one.trans_le C.bound
  have hp := (mul_nonneg (inv_nonneg.mpr hΛ.le) (sq_nonneg _)).trans hl
  have hu : ⟪C.b z,toEuclideanLin (C.G z.1)⁻¹ (C.b z)⟫ ≤ C.sq z ^ 2 := by
    rw [h]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hsq : (Real.sqrt C.Λ * C.sq z)^2 = C.Λ * C.sq z ^ 2 := by
    rw [mul_pow,Real.sq_sqrt hΛ.le]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),hsq]
    exact (inv_mul_le_iff₀ hΛ).mp (hl.trans hu)
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),hsq]
    exact (spectral_upper C hy _).trans (mul_le_mul_of_nonneg_left hu hΛ.le)
  · rw [← sq_le_sq₀ (norm_nonneg _) hs,h]
    exact (le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right (sq_nonneg _))
  · rw [← sq_le_sq₀ (norm_nonneg _) hs,h]
    exact le_add_of_nonneg_left (add_nonneg hp (sq_nonneg _))

#print axioms spectral_upper
#print axioms bounds

end DefinableGradient.Levels.WorkSquare
