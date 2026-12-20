module

public import DefinableGradient.FrameRestriction

/-! # Reading both blocks of the derivative of the complete frame -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart.FrameSmooth
open Time Formula Minimum OMinimal

variable {m k d : ℕ}

/-- Lemma 2.46 (nri:s2:frame, eq:chart:finalbound). The embeddings
of the base and normal blocks preserve lengths. Each column block
therefore has operator norm at most that of the full matrix. -/
theorem column_norms (A : Matrix (Fin d) (Fin m) ℝ) (N : Matrix (Fin d) (Fin k) ℝ) :
    ‖A‖ ≤ ‖columns A N‖ ∧ ‖N‖ ≤ ‖columns A N‖ := by
  constructor
  · rw [l2_opNorm_def A]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    have h : ‖toEuclideanLin (columns A N) (concatenate v 0)‖ ≤
        ‖columns A N‖ * ‖concatenate v (0 : Point k)‖ := chart_action_bound _ _
    have he : ‖concatenate v (0 : Point k)‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat]
      simp
    rw [columns_action, map_zero, add_zero, he] at h
    exact h
  · rw [l2_opNorm_def N]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    have h : ‖toEuclideanLin (columns A N) (concatenate 0 v)‖ ≤
        ‖columns A N‖ * ‖concatenate (0 : Point m) v‖ := chart_action_bound _ _
    have he : ‖concatenate (0 : Point m) v‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat]
      simp
    rw [columns_action, map_zero, zero_add, he] at h
    exact h

#print axioms column_norms

/-- Lemma 2.46 (nri:s2:frame, eq:chart:finalbound). Differentiate
the linear juxtaposition of DP and N. The same estimate for DS
bounds both D²P and DN with no change of norm. -/
theorem block_derivatives {P : Point m → Point d}
    {N : Point m → Matrix (Fin d) (Fin k) ℝ} {u : Point m}
    (hp : DifferentiableAt ℝ (jacobian P) u) (hn : DifferentiableAt ℝ N u) :
    let S := fun y ↦ columns (jacobian P y) (N y)
    ‖fderiv ℝ (fderiv ℝ P) u‖ ≤ ‖fderiv ℝ S u‖ ∧ ‖fderiv ℝ N u‖ ≤ ‖fderiv ℝ S u‖ := by
  intro S
  have hd (v) : fderiv ℝ S u v =
      columns (fderiv ℝ (jacobian P) u v) (fderiv ℝ N u v) := by
    let T := (RankAux.juxtapose m d k).toContinuousLinearMap
    have h := T.hasFDerivAt.comp u (hp.hasFDerivAt.prodMk hn.hasFDerivAt)
    exact congrArg (fun L ↦ L v) h.fderiv
  have he : chartAction ∘ jacobian P = fderiv ℝ P := by
    funext y
    change (toEuclideanLin (jacobian P y)).toContinuousLinearMap = _
    rw [jacobian, LinearEquiv.apply_symm_apply]
    rfl
  have h (v : Point m) := column_norms (fderiv ℝ (jacobian P) u v) (fderiv ℝ N u v)
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ S u)) ?_
    intro v
    rw [← he, (chartAction.hasFDerivAt.comp u hp.hasFDerivAt).fderiv]
    refine le_trans ?_ ((fderiv ℝ S u).le_opNorm v)
    rw [hd]
    exact (h v).1
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ S u)) ?_
    intro v
    refine le_trans ?_ ((fderiv ℝ S u).le_opNorm v)
    rw [hd]
    exact (h v).2

#print axioms block_derivatives

end DefinableGradient.NormalChart.FrameSmooth
