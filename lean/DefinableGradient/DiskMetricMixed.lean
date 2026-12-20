module

public import DefinableGradient.DiskMetricCancel

/-! # Cancellation and the two reverse cross products -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric), the two Dᵧγ terms of
eq:disk:cancel cancel after applying 𝒬ᵀ𝒜. -/
theorem mixed (hy : y ∈ C.W) (hz : z ∈ C.D) :
    (Q C y z)ᵀ * A C y * jacobian (fun x ↦ v C (x, z)) y = S C y z + R C y z := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro c
  have h₁ := cancel_first C hy hz c
  have h₂ := cancel_second C hy hz c
  have h₃ := R_apply C y z c
  have hv := (v_derivatives C hy hz c 0).1
  dsimp only at h₁ h₂ h₃
  rw [rectangular_action,jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe,
    hv,Q_transpose,h₁,← hv,h₂,map_add toEuclideanLin,LinearMap.add_apply,h₃,sub_smul,neg_smul]
  change _ - toEuclideanLin (jacobian C.P y)ᵀ _ + _ =
    _ + (-toEuclideanLin (jacobian C.P y)ᵀ (chartAction (fderiv ℝ C.𝓜 y c) (w C (y,z))) - _)
  abel

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-rows), transpose symmetry of 𝒜. -/
theorem A_transpose (hy : y ∈ C.U) : (A C y)ᵀ = A C y := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro c
  apply ext_inner_left ℝ
  intro b
  rw [pair_transpose,real_inner_comm c _,A_symm C hy]

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-rows), the reverse cross
products with the base and disk derivatives. -/
theorem reverse_cross (hy : y ∈ C.W) (hz : z ∈ C.D) :
    (jacobian (fun x ↦ v C (x, z)) y)ᵀ * A C y * Q C y z = S C y z + (R C y z)ᵀ ∧
    (jacobian (fun r ↦ v C (y, r)) z)ᵀ * A C y * Q C y z = 0 := by
  have h₁ := congrArg Matrix.transpose (mixed C hy hz)
  have h₂ := congrArg Matrix.transpose (perpendicular C hy hz)
  have hu := C.baseW.1.1 hy
  rw [transpose_mul,transpose_mul,transpose_transpose,A_transpose C hu,← Matrix.mul_assoc,
    transpose_add,← S_symmetric C hu] at h₁
  rw [transpose_mul,transpose_mul,transpose_transpose,A_transpose C hu,← Matrix.mul_assoc,
    transpose_zero] at h₂
  exact ⟨h₁,h₂⟩

#print axioms mixed
#print axioms A_transpose
#print axioms reverse_cross

end DefinableGradient.NormalChart.DiskMetric
