module

public import DefinableGradient.InverseColumns
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # Variation of the block columns in Lemma 2.45 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}

/-- Lemma 2.45 (eq:chart:variation), matrix action as a continuous linear map. -/
def chartAction {a b : ℕ} : Matrix (Fin a) (Fin b) ℝ →L[ℝ] (Point b →L[ℝ] Point a) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

/-- Lemma 2.45 (eq:chart:variation), the rectangular frame acts with
operator norm given by the Euclidean matrix norm. -/
theorem chart_action_bound {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (v : Point b) :
    ‖chartAction A v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  exact (chartAction A).le_opNorm v

/-- Lemma 2.45 (eq:chart:variation), contraction of the second projection. -/
theorem chart_second_bound {a b : ℕ} (s : Point a) (t : Point b) :
    ‖t‖ ≤ ‖concatenate s t‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Lemma 2.45 (eq:chart:variation), action of the two column blocks. -/
theorem ChartBounds.block_apply (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (b : Point m) (hb' : b ∈ U) (s : Point m) (t : Point k) :
    chartAction (S b) (concatenate s t) = fderiv ℝ P b s + chartAction (N b) t := by
  have he : chartAction (jacobian P b) s = fderiv ℝ P b s := by
    change Matrix.toEuclideanLin (jacobian P b) s = _
    simp [jacobian]
  rw [hb.block b hb', ← he]
  exact columns_action _ _ s t

/-- Lemma 2.45 (eq:chart:variation), differentiate S(b)(s,t) along
the base. Both terms come from the same base increment. -/
theorem ChartBounds.block_deriv (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (ho : IsOpen U) (b : Point m) (hb' : b ∈ U) (s : Point m) (t : Point k) :
    let B := fun y ↦ chartAction (S y) (concatenate s t)
    DifferentiableAt ℝ B b ∧ ∀ r : Point m,
      fderiv ℝ B b r = fderiv ℝ (fderiv ℝ P) b r s + chartAction (fderiv ℝ N b r) t := by
  intro B
  have hne : (p.val : WithTop ℕ∞) ≠ 0 := by exact_mod_cast p.pos.ne'
  have hpd : ContDiffOn ℝ p.val (fderiv ℝ P) U :=
    hb.regularP.fderiv_of_isOpen ho (by simp)
  have hdP := ((hpd.differentiableOn hne).differentiableAt (ho.mem_nhds hb')).hasFDerivAt
  have hdN := ((hb.regularN.differentiableOn hne).differentiableAt (ho.mem_nhds hb')).hasFDerivAt
  have h₁ := hdP.clm_apply (hasFDerivAt_const s b)
  have h₂ := (chartAction.hasFDerivAt.comp b hdN).clm_apply (hasFDerivAt_const t b)
  have he : B =ᶠ[𝓝 b] fun y ↦ fderiv ℝ P y s + chartAction (N y) t := by
    filter_upwards [ho.mem_nhds hb'] with y hy
    exact hb.block_apply y hy s t
  have hd := (h₁.add h₂).congr_of_eventuallyEq (f₁ := B) he
  refine ⟨hd.differentiableAt, ?_⟩
  intro r
  rw [hd.fderiv]
  simp

/-- Lemma 2.45 (eq:chart:variation), use the joint derivative bound in
eq:chart:bounds before applying the mean value inequality. -/
theorem ChartBounds.block_lipschitz (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (ho : IsOpen U) {D : Set (Point m)} (hD : Convex ℝ D)
    (hsub : D ⊆ U) {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ y ∈ D, ‖fderiv ℝ (fderiv ℝ P) y‖ + ‖fderiv ℝ N y‖ ≤ K)
    {u b : Point m} (hu : u ∈ D) (hb' : b ∈ D) (s : Point m) (t : Point k) :
    ‖chartAction (S b) (concatenate s t) - chartAction (S u) (concatenate s t)‖ ≤
      K * ‖concatenate s t‖ * ‖b - u‖ := by
  let B := fun y ↦ chartAction (S y) (concatenate s t)
  apply hD.norm_image_sub_le_of_norm_fderiv_le (f := B) (𝕜 := ℝ)
    (fun y hy ↦ (hb.block_deriv ho y (hsub hy) s t).1) _ hu hb'
  intro y hy
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg _))
  intro r
  rw [(hb.block_deriv ho y (hsub hy) s t).2 r]
  refine (norm_add_le _ _).trans ?_
  let A := fderiv ℝ (fderiv ℝ P) y
  let C := fderiv ℝ N y
  calc
    _ ≤ (‖A‖ * ‖r‖) * ‖concatenate s t‖ + (‖C‖ * ‖r‖) * ‖concatenate s t‖ := by
      apply add_le_add
      · exact ((A r).le_opNorm s).trans
          (mul_le_mul (A.le_opNorm r) (Fourth.norm_first s t) (norm_nonneg _) (by positivity))
      · exact (chart_action_bound (C r) t).trans
          (mul_le_mul (C.le_opNorm r) (chart_second_bound s t) (norm_nonneg _) (by positivity))
    _ = (‖A‖ + ‖C‖) * ‖concatenate s t‖ * ‖r‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hbd y hy) (norm_nonneg _)) (norm_nonneg _)

#print axioms chartAction
#print axioms chart_action_bound
#print axioms chart_second_bound
#print axioms ChartBounds.block_apply
#print axioms ChartBounds.block_deriv
#print axioms ChartBounds.block_lipschitz

end DefinableGradient.NormalChart
