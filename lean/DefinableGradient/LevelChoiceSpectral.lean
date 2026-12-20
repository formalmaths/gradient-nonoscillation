module

public import DefinableGradient.LevelChoiceFixed

/-! # Spectral lower bound for the cost -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Level)

/-- Lemma 3.21 (lem:level-choice), diagonalize G in an orthonormal
eigenbasis and use that every eigenvalue belongs to (0, Λ]. -/
theorem spectral {y} (hy : y ∈ C.U) (b : Point C.m) :
    C.Λ⁻¹ * ‖b‖ ^ 2 ≤ ⟪b,toEuclideanLin (C.G y)⁻¹ b⟫ := by
  obtain ⟨hT,hG⟩ := C.metric.2.2.1 _ hy
  have hΛ := (max_le_iff.mp (C.metric.2.2.2 y hy)).1
  let V := hG.1.eigenvectorBasis
  rw [← real_inner_self_eq_norm_sq,← V.sum_inner_mul_inner,← V.sum_inner_mul_inner b
    (toEuclideanLin (C.G y)⁻¹ b),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let μ := hG.1.eigenvalues i
  have hm : 0 < μ := hG.eigenvalues_pos i
  have hv : toEuclideanLin (C.G y) (V i) = μ • V i := by
    exact congrArg (WithLp.toLp 2) (hG.1.mulVec_eigenvectorBasis i)
  have hu : μ ≤ C.Λ := by
    have h : ‖toEuclideanLin (C.G y) (V i)‖ ≤ C.Λ * ‖V i‖ := Freezing.action hΛ _
    rw [hv,norm_smul,Real.norm_of_nonneg hm.le,V.orthonormal.1 i,mul_one,mul_one] at h
    exact h
  have hd : IsUnit (C.G y).det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have he : ⟪V i,toEuclideanLin (C.G y)⁻¹ b⟫ = μ⁻¹ * ⟪V i,b⟫ := by
    symm
    apply mul_left_cancel₀ hm.ne'
    rw [mul_inv_cancel_left₀ hm.ne',← real_inner_smul_left,← hv,← DiskMetric.pair_transpose,
      ← hT,← Rotation.act_mul,mul_nonsing_inv _ hd,Rotation.act_one]
  rw [he,real_inner_comm b (V i),mul_left_comm (⟪b,V i⟫) μ⁻¹]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hm hu) (mul_self_nonneg _)

/-- Lemma 3.21 (lem:level-choice), the stated lower bound on L. -/
theorem lower {z} (hz : z ∈ C.E) {p} (hp : p ∈ C.fixed z) :
    C.Λ⁻¹ * ‖p.2.1‖^2 + ‖p.2.2‖^2 ≤ C.F z.1 p := by
  have hy := (attainable C hz).1
  rw [C.cost _ hy _ ((fixed_properties C hz).2.1 p hp)]
  exact add_le_add (spectral C hy _) le_rfl

#print axioms spectral
#print axioms lower

end DefinableGradient.Levels.Choice
