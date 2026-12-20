module

public import DefinableGradient.FootRules

/-! # Control of the weighted chord derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)

variable {y s : Point C.m} {z : Point C.k}

/-- Lemma 3.13 (nri:glorder:dual). Bound the
right hand side of eq:disk:partial term by term. -/
theorem chord_control
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    (hy : y ∈ base C) (hz : z ∈ enlarged C) (hs : s ∈ closedUnit C)
    {H B t : ℝ} (ht : t ≤ 1)
    (ha : ‖fderiv ℝ C.a y‖ ≤ t) (hb : ‖fderiv ℝ C.P y‖ ≤ H)
    (hp : ‖fderiv ℝ C.P (shift C y s) - fderiv ℝ C.P y‖ ≤ t)
    (hw : ‖chord C ι ((y, z), s)‖ ≤ B) :
    C.a y * ‖fderiv ℝ (fun x ↦ chord C ι ((x,z),s)) y‖ ≤ (1 + (H + 1) + B) * t := by
  let A := fderiv ℝ C.P (shift C y s)
  let Q := fderiv ℝ C.P y
  let D := fderiv ℝ C.a y
  let w := chord C ι ((y,z),s)
  have hA : ‖A‖ ≤ H + 1 := by
    have he : A = Q + (A - Q) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hb (hp.trans ht))
  have h₀ := (norm_nonneg _).trans ha
  have h₁ : ‖s‖ ≤ 1 := by simpa only [closedUnit,Metric.mem_closedBall,dist_zero_right] using hs
  have h₂ : ‖A.comp (D.smulRight s)‖ ≤ (H + 1) * t := by
    refine (A.opNorm_comp_le _).trans (mul_le_mul hA ?_ (norm_nonneg _) ((norm_nonneg _).trans hA))
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_of_le_one_right (norm_nonneg _) h₁).trans ha
  have h₃ : ‖D.smulRight w‖ ≤ t * B := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul ha hw (norm_nonneg _) h₀
  have he : A.comp (ContinuousLinearMap.id ℝ _ + D.smulRight s) - Q - D.smulRight w =
      (A - Q) + A.comp (D.smulRight s) - D.smulRight w := by
    rw [ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_id]
    abel
  rw [← Real.norm_of_nonneg (C.width.2.1 _ hy.1).le,← norm_smul,partial_chord C ι hi hy hz hs]
  change ‖A.comp (ContinuousLinearMap.id ℝ _ + D.smulRight s) - Q - D.smulRight w‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hp h₂))
    h₃).trans_eq (by ring))

#print axioms chord_control

end DefinableGradient.NormalChart.Foot
