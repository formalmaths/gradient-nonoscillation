module

public import DefinableGradient.FootRules

/-! # Weighted derivatives of the operator coefficients -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

/-- Lemma 3.13 (nri:glorder:dual), taking the transpose of DP
preserves the Euclidean operator norm. -/
theorem tangent_transpose (m d : ℕ) :
    ∃ L : (Point m →L[ℝ] Point d) →L[ℝ] (Point d →L[ℝ] Point m),
      (∀ A, ‖L A‖ = ‖A‖) ∧ ∀ P : Point m → Point d, ∀ y,
        L (fderiv ℝ P y) = chartAction (jacobian P y)ᵀ := by
  let T : (Point m →L[ℝ] Point d) →L[ℝ] Matrix (Fin d) (Fin m) ℝ :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).symm.toLinearMap
      |>.toContinuousLinearMap
  let R := (transposeLinearEquiv (Fin d) (Fin m) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨chartAction.comp (R.comp T),fun A ↦ ?_,fun _ _ ↦ rfl⟩
  change ‖chartAction (T A)ᵀ‖ = ‖A‖
  have he (B : Matrix (Fin m) (Fin d) ℝ) : ‖chartAction B‖ = ‖B‖ := by
    rw [l2_opNorm_def]; rfl
  rw [he,← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose,l2_opNorm_def]
  change ‖(toEuclideanLin (toEuclideanLin.symm A.toLinearMap)).toContinuousLinearMap‖ = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Lemma 3.13 (nri:glorder:dual), apply a fixed linear isometry to
a differentiable coefficient and retain its weighted bound. -/
theorem linear_bound {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : X} {a t : ℝ} {g : X → E}
    (T : E →L[ℝ] F) (he : ∀ A, ‖T A‖ = ‖A‖) (hd : DifferentiableAt ℝ g x)
    (ha : 0 ≤ a) (hb : a * ‖fderiv ℝ g x‖ ≤ t) :
    DifferentiableAt ℝ (T ∘ g) x ∧ a * ‖fderiv ℝ (T ∘ g) x‖ ≤ t := by
  have h := T.hasFDerivAt.comp x hd.hasFDerivAt
  refine ⟨h.differentiableAt,?_⟩
  rw [h.fderiv]
  refine (mul_le_mul_of_nonneg_left ?_ ha).trans hb
  apply (T.comp (fderiv ℝ g x)).opNorm_le_bound (norm_nonneg _)
  intro b
  rw [ContinuousLinearMap.comp_apply,he]
  exact (fderiv ℝ g x).le_opNorm _

#print axioms tangent_transpose
#print axioms linear_bound

end DefinableGradient.NormalChart.Foot
