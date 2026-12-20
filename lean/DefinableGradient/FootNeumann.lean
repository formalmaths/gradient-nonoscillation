module

public import DefinableGradient.FootFixed
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Neumann inversion of the displacement derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable {m : ℕ} {J g : Mat m} {H : ℝ}

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:solution), use the Neumann
series for g⁻¹J and absorb the error in the bound for J⁻¹. -/
theorem neumann (hg : ‖g⁻¹‖ ≤ H) (hj : ‖1 - g⁻¹ * J‖ ≤ 1 / 2) :
    J.det ≠ 0 ∧ ‖J⁻¹‖ ≤ 2 * H := by
  have hh := IsUnit.one_sub_of_norm_lt_one (hj.trans_lt (by norm_num : (1 : ℝ) / 2 < 1))
  rw [sub_sub_cancel] at hh
  have hu := (isUnit_iff_isUnit_det _).mp hh
  rw [Matrix.det_mul] at hu
  have hn := (mul_ne_zero_iff.mp hu.ne_zero).2
  have he : (1 - g⁻¹ * J) * J⁻¹ = J⁻¹ - g⁻¹ := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
      mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hn),Matrix.mul_one]
  have hb := (l2_opNorm_mul (1 - g⁻¹ * J) J⁻¹).trans
    (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  rw [he] at hb
  exact ⟨hn,by linarith only [hg,hb,norm_le_norm_sub_add J⁻¹ g⁻¹]⟩

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:solution), transfer nonsingularity
of the matrix to the continuous linear map for implicit differentiation. -/
theorem invertible {f : Point m → Point m} {x : Point m}
    (h : (jacobian f x).det ≠ 0) : (fderiv ℝ f x).IsInvertible := by
  have hu := isUnit_iff_ne_zero.mpr h
  have he : fderiv ℝ f x = chartAction (jacobian f x) := by
    ext1 v
    change _ = toEuclideanLin (jacobian f x) v
    rw [jacobian,LinearEquiv.apply_symm_apply]
    rfl
  rw [he]
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := chartAction (jacobian f x)⁻¹)
  · ext1 v
    change toEuclideanLin (jacobian f x) (toEuclideanLin (jacobian f x)⁻¹ v) = v
    rw [← rectangular_action,mul_nonsing_inv _ hu,Rotation.act_one]
  · ext1 v
    change toEuclideanLin (jacobian f x)⁻¹ (toEuclideanLin (jacobian f x) v) = v
    rw [← rectangular_action,nonsing_inv_mul _ hu,Rotation.act_one]

#print axioms neumann
#print axioms invertible

end DefinableGradient.NormalChart.Foot
