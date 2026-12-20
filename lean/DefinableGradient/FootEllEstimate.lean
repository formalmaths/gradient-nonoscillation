module

public import DefinableGradient.FootEll

/-! # Quantitative bound at fixed physical displacement -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:fixed), the chain rule
correction is small uniformly for bounded z and ‖Da‖ ≤ 1. -/
theorem ell_estimate {y} (hy : y ∈ C.U) {z} (hz : z ∈ enlarged C)
    (hp : DifferentiableAt ℝ (phi C ψ) (y, z)) (ha : ‖fderiv ℝ C.a y‖ ≤ 1)
    {t : ℝ} (ht : ‖fderiv ℝ (fun x ↦ phi C ψ (x, z)) y - ContinuousLinearMap.id ℝ _‖ +
      (C.a y)⁻¹ * ‖fderiv ℝ (fun r ↦ phi C ψ (y, r)) z‖ ≤ t) :
    ‖fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y - ContinuousLinearMap.id ℝ _‖ ≤
      t * (1 + (C.K + 2)) := by
  have h₀ := C.width.2.1 _ hy
  have hz' : ‖z‖ < C.K + 2 := by simpa only [enlarged,Metric.mem_ball,dist_zero_right] using hz
  have hY := (le_add_of_nonneg_right (by positivity)).trans ht
  have hZ := (le_add_of_nonneg_left (norm_nonneg _)).trans ht
  have ht₀ := (norm_nonneg _).trans hY
  rw [ell_derivative C ψ hy hp,sub_right_comm,mul_add t,mul_one]
  refine (norm_sub_le _ _).trans (add_le_add hY ?_)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (C.a y)⁻¹),
    ContinuousLinearMap.norm_smulRight_apply]
  let L := fderiv ℝ (fun r ↦ phi C ψ (y,r)) z
  have h := (mul_le_of_le_one_left (norm_nonneg (L z)) ha).trans (L.le_opNorm z)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (C.a y)⁻¹)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hZ hz'.le (norm_nonneg _) ht₀

#print axioms ell_estimate

end DefinableGradient.NormalChart.Foot
