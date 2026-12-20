module

public import DefinableGradient.FootRules

/-! # Base derivative of the expanded normal equation -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {a B H D K t : ℝ} {d m k : ℕ}

/-- Lemma 3.13 (nri:glorder:dual). Expand the
two summands in the residual using the product rule. -/
theorem expanded_bound {J : X → Point d →L[ℝ] Point m}
    {M : X → Point d →L[ℝ] Point d} {w : X → Point d} {p : X → Point m} {z : Point k}
    (hj : DifferentiableAt ℝ J x) (hm : DifferentiableAt ℝ M x)
    (hw : DifferentiableAt ℝ w x) (hp : DifferentiableAt ℝ p x) (ha : 0 < a)
    (hz : ‖z‖ ≤ K) (hj₀ : ‖J x‖ ≤ H) (hm₀ : ‖M x‖ ≤ H) (hw₀ : ‖w x‖ ≤ B)
    (hp₀ : ‖p x‖ ≤ 1) (hj₁ : a * ‖fderiv ℝ J x‖ ≤ t) (hm₁ : a * ‖fderiv ℝ M x‖ ≤ t)
    (hw₁ : a * ‖fderiv ℝ w x‖ ≤ D * t) (hp₁ : a * ‖fderiv ℝ p x‖ ≤ t) :
    a * ‖fderiv ℝ (fun y ↦ J y (M y (w y)) -
      ((2 : ℝ)⁻¹ * (1 - ‖z‖ ^ 2 - ⟪w y, M y (w y)⟫)) • p y) x‖ ≤
      (H * (H * D + B) + H * B + (1 + K ^ 2 + B * (H * B)) +
        B * (H * D + B) + D * (H * B)) * t := by
  let v := fun y ↦ M y (w y)
  have hv : DifferentiableAt ℝ v x := hm.clm_apply hw
  have hH := (norm_nonneg _).trans hm₀
  have hB := (norm_nonneg _).trans hw₀
  have hv₀ : ‖v x‖ ≤ H * B :=
    ((M x).le_opNorm _).trans (mul_le_mul hm₀ hw₀ (norm_nonneg _) hH)
  have hv₁ := eval_bound hm hw ha.le hm₀ hw₀ hm₁ hw₁
  have h₁ := eval_bound hj hv ha.le hj₀ hv₀ hj₁ hv₁
  let g := fun y ↦ ⟪w y, v y⟫
  let c := fun y ↦ (2 : ℝ)⁻¹ * (1 - ‖z‖ ^ 2 - g y)
  have hg : DifferentiableAt ℝ g x := hw.inner ℝ hv
  have hc := (hg.hasFDerivAt.const_sub (1 - ‖z‖ ^ 2)).const_smul (2 : ℝ)⁻¹
  have hc₀ : ‖c x‖ ≤ 1 + K ^ 2 + B * (H * B) := by
    unfold c
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ?_
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · rw [norm_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      gcongr
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hw₀ hv₀ (norm_nonneg _) hB)
  have hc₁ : a * ‖fderiv ℝ c x‖ ≤ B * (H * (D * t) + t * B) + D * t * (H * B) := by
    change a * ‖fderiv ℝ ((2 : ℝ)⁻¹ • fun y ↦ 1 - ‖z‖ ^ 2 - g y) x‖ ≤ _
    rw [hc.fderiv,norm_smul,norm_neg]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (by norm_num)) ha.le).trans (inner_bound hw hv ha hw₀ hv₀ hw₁ hv₁)
  have hc' : DifferentiableAt ℝ c x := hc.differentiableAt
  have h₂ := smul_bound hc' hp ha.le hc₀ hp₀ hc₁ hp₁
  change a * ‖fderiv ℝ ((fun y ↦ J y (v y)) - c • p) x‖ ≤ _
  rw [fderiv_sub (hj.clm_apply hv) (hc'.smul hp)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ha.le).trans ?_
  rw [mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

#print axioms expanded_bound

end DefinableGradient.NormalChart.Foot
