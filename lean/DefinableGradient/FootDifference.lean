module

public import DefinableGradient.FootBound

/-! # The two contributions to the displacement Jacobian error -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jac-uniform), expand
the difference into graph variation and the rank-one term. -/
theorem jac_error {d m : ℕ} {J Q : Matrix (Fin d) (Fin m) ℝ} {M : Mat d}
    {p : Point m} {w : Point d} {H B t : ℝ} (hH : 1 ≤ H) (hB : 0 < B)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hj : ‖J‖ ≤ H) (hm : ‖M‖ ≤ H)
    (hq : ‖Q - J‖ ≤ t) (hp : ‖p‖ ≤ t) (hw : ‖w‖ ≤ B) :
    ‖(Jᵀ + vecMulVec p.ofLp w.ofLp) * M * Q - Jᵀ * M * J‖ ≤
      (H * H + B * H * (H + 1)) * t := by
  have hH' := zero_lt_one.trans_le hH
  have ht' := ht.1
  have hq' : ‖Q‖ ≤ H + 1 := by
    have he := norm_add_le (Q - J) J
    rw [sub_add_cancel] at he
    linarith [ht.2]
  have hj' : ‖Jᵀ‖ ≤ H := by
    rwa [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
  have hu : ‖vecMulVec p.ofLp w.ofLp‖ ≤ t * B := (tensor_bound _ _).trans (by gcongr)
  have h₁ : ‖Jᵀ * M * (Q - J)‖ ≤ H * H * t := by
    refine (l2_opNorm_mul _ _).trans ?_
    have := (l2_opNorm_mul Jᵀ M).trans (mul_le_mul hj' hm (norm_nonneg _) hH'.le)
    gcongr
  have h₂ : ‖vecMulVec p.ofLp w.ofLp * M * Q‖ ≤ t * B * H * (H + 1) := by
    refine (l2_opNorm_mul _ _).trans ?_
    have := (l2_opNorm_mul _ M).trans (mul_le_mul hu hm (norm_nonneg _) (by positivity))
    gcongr
  rw [Matrix.add_mul,Matrix.add_mul,add_sub_right_comm,← Matrix.mul_sub]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

variable (C : Disk)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:coeff), read off the individual
bounds needed to form the contraction. -/
theorem parts {y : Point C.m} {H : ℝ}
    (h : ‖fderiv ℝ C.P y‖ + ‖C.N y‖ + ‖C.M (C.P y)‖ + ‖(C.M (C.P y))⁻¹‖ +
      ‖(C.g y)⁻¹‖ + ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ H) :
    ‖fderiv ℝ C.P y‖ ≤ H ∧ ‖C.M (C.P y)‖ ≤ H ∧ ‖(C.g y)⁻¹‖ ≤ H ∧
      ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ H := by
  have hn := norm_nonneg (C.N y)
  have hp := norm_nonneg (fderiv ℝ C.P y)
  have hm := norm_nonneg (C.M (C.P y))
  have hi := norm_nonneg ((C.M (C.P y))⁻¹)
  have hg := norm_nonneg ((C.g y)⁻¹)
  have hG := norm_nonneg (C.G y)
  have hGi := norm_nonneg ((C.G y)⁻¹)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

#print axioms jac_error
#print axioms parts

end DefinableGradient.NormalChart.Foot
