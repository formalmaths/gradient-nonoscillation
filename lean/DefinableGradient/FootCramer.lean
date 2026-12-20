module

public import DefinableGradient.FootDefinable
public import DefinableGradient.ExteriorDifferential

/-! # Uniform inversion by Cramer's rule on the bounded coercive family -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:coeff), the extreme value
argument for the inverse. The closed family of matrices has no singular
element. Cramer's formula is continuous on that family. -/
theorem cramer_bound (m : ℕ) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∃ B : ℝ, ∀ M : Mat m, ‖M‖ ≤ R →
      (∀ x : Point m, c * ‖x‖ ^ 2 ≤ ⟪x, toEuclideanLin M x⟫) →
      M.det ≠ 0 ∧ ‖M⁻¹‖ ≤ B := by
  let F := {M : Mat m | ∀ x : Point m, c * ‖x‖ ^ 2 ≤ ⟪x, toEuclideanLin M x⟫}
  have hF : IsClosed F := by
    unfold F
    rw [ofPred_forall]
    apply isClosed_iInter
    intro x
    have ha : Continuous (fun M : Mat m ↦ chartAction M x) :=
      chartAction.continuous.clm_apply continuous_const
    exact isClosed_le continuous_const (continuous_const.inner ha)
  have hn (M : Mat m) (h : M ∈ F) : M.det ≠ 0 := by
    have hinj : Function.Injective (toEuclideanLin M) := by
      intro x y he
      by_contra hne
      have h₁ := h (x - y)
      rw [map_sub,he,sub_self,inner_zero_right] at h₁
      exact (mul_pos hc (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))).not_ge h₁
    have hi : Function.Injective M.mulVec := by
      intro x y he
      exact congrArg WithLp.ofLp (hinj (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y)
        (congrArg (WithLp.toLp 2) he))
    exact ((isUnit_iff_isUnit_det M).mp (mulVec_injective_iff_isUnit.mp hi)).ne_zero
  have hK := (isCompact_closedBall (0 : Mat m) R).inter_right hF
  have hi : ContinuousOn (fun M : Mat m ↦ M⁻¹) (Metric.closedBall 0 R ∩ F) := by
    intro M hM
    have hi' : ContinuousAt (fun A : Mat m ↦ (A.det)⁻¹ • A.adjugate) M :=
      (continuous_id.matrix_det.continuousAt.inv₀ (hn M hM.2)).smul
        continuous_id.matrix_adjugate.continuousAt
    simp only [Matrix.inv_def,Ring.inverse_eq_inv']
    exact hi'.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hi
  refine ⟨B,fun M hm hl ↦ ⟨hn M hl,hB M ⟨?_,hl⟩⟩⟩
  rwa [Metric.mem_closedBall,dist_zero_right]

#print axioms cramer_bound

end DefinableGradient.NormalChart.Foot
