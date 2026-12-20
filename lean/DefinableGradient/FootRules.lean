module

public import DefinableGradient.FootPartial
public import DefinableGradient.FootVertical

/-! # Weighted product estimates for the base derivative of the disk equation -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : X} {a A B H K : ℝ}

/-- Lemma 3.13 (nri:glorder:dual). Product rule
estimate for evaluation of a varying linear operator. -/
theorem eval_bound {T : X → E →L[ℝ] F} {v : X → E}
    (ht : DifferentiableAt ℝ T x) (hv : DifferentiableAt ℝ v x) (ha : 0 ≤ a)
    (ht₀ : ‖T x‖ ≤ H) (hv₀ : ‖v x‖ ≤ K)
    (ht₁ : a * ‖fderiv ℝ T x‖ ≤ A) (hv₁ : a * ‖fderiv ℝ v x‖ ≤ B) :
    a * ‖fderiv ℝ (fun y ↦ T y (v y)) x‖ ≤ H * B + A * K := by
  have hH := (norm_nonneg _).trans ht₀
  have hh : ‖(fderiv ℝ T x).flip (v x)‖ ≤ ‖fderiv ℝ T x‖ * K := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg (norm_nonneg _)
      ((norm_nonneg _).trans hv₀))
    intro b hb
    exact ((fderiv ℝ T x b).le_opNorm _).trans
      (mul_le_mul (Freezing.unit_apply le_rfl hb.le) hv₀ (norm_nonneg _) (norm_nonneg _))
  rw [(ht.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((T x).opNorm_comp_le _) hh)) ha).trans ?_
  rw [mul_add,mul_left_comm a,← mul_assoc a]
  exact add_le_add (mul_le_mul ht₀ hv₁ (by positivity) hH)
    (mul_le_mul_of_nonneg_right ht₁ ((norm_nonneg _).trans hv₀))

/-- Lemma 3.13 (nri:glorder:dual), product rule for Γ times the gradient. -/
theorem smul_bound {c : X → ℝ} {v : X → E}
    (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x) (ha : 0 ≤ a)
    (hc₀ : ‖c x‖ ≤ H) (hv₀ : ‖v x‖ ≤ K)
    (hc₁ : a * ‖fderiv ℝ c x‖ ≤ A) (hv₁ : a * ‖fderiv ℝ v x‖ ≤ B) :
    a * ‖fderiv ℝ (fun y ↦ c y • v y) x‖ ≤ H * B + A * K := by
  change a * ‖fderiv ℝ (c • v) x‖ ≤ _
  rw [(hc.hasFDerivAt.smul hv.hasFDerivAt).fderiv]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha).trans ?_
  rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply,mul_add,mul_left_comm a,← mul_assoc a]
  exact add_le_add (mul_le_mul hc₀ hv₁ (by positivity) ((norm_nonneg _).trans hc₀))
    (mul_le_mul hc₁ hv₀ (norm_nonneg _) ((mul_nonneg ha (norm_nonneg _)).trans hc₁))

/-- Lemma 3.13 (nri:glorder:dual), product rule for the chord pairing. -/
theorem inner_bound {d : ℕ} {v w : X → Point d}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (ha : 0 < a)
    (hv₀ : ‖v x‖ ≤ H) (hw₀ : ‖w x‖ ≤ K)
    (hv₁ : a * ‖fderiv ℝ v x‖ ≤ A) (hw₁ : a * ‖fderiv ℝ w x‖ ≤ B) :
    a * ‖fderiv ℝ (fun y ↦ ⟪v y, w y⟫) x‖ ≤ H * B + A * K := by
  have hH := (norm_nonneg _).trans hv₀
  have hK := (norm_nonneg _).trans hw₀
  have hA := (mul_nonneg ha.le (norm_nonneg _)).trans hv₁
  have hB := (mul_nonneg ha.le (norm_nonneg _)).trans hw₁
  rw [(hv.hasFDerivAt.inner ℝ hw.hasFDerivAt).fderiv,mul_comm,← le_div_iff₀ ha]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro b hb
  rw [ContinuousLinearMap.comp_apply,fderivInnerCLM_apply,Real.norm_eq_abs,le_div_iff₀ ha,mul_comm]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))) ha.le).trans ?_
  change a * (‖v x‖ * ‖fderiv ℝ w x b‖ + ‖fderiv ℝ v x b‖ * ‖w x‖) ≤ _
  rw [mul_add,mul_left_comm a,← mul_assoc a]
  have hd₁ := (mul_le_mul_of_nonneg_left
    (Freezing.unit_apply (le_refl ‖fderiv ℝ v x‖) hb.le) ha.le).trans hv₁
  have hd₂ := (mul_le_mul_of_nonneg_left
    (Freezing.unit_apply (le_refl ‖fderiv ℝ w x‖) hb.le) ha.le).trans hw₁
  exact add_le_add (mul_le_mul hv₀ hd₂ (by positivity) hH)
    (mul_le_mul hd₁ hw₀ (norm_nonneg _) hA)

#print axioms eval_bound
#print axioms smul_bound
#print axioms inner_bound

end DefinableGradient.NormalChart.Foot
