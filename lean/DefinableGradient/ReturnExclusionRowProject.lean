module

public import DefinableGradient.ReturnExclusionRow

/-! # The action of the polar matrix on a differentiable vector -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

/-- Proposition 6.8 (prop:return, eq:return-row-family).
The action of P on a C¹ vector field is C¹. -/
theorem projected_regular {m : ℕ} {V : Set (ℝ × ℝ)} {Y u : ℝ × ℝ → Point (m + 1)}
    (hc : ContDiffOn ℝ 1 Y V) (hu : ContDiffOn ℝ 1 u V) :
    ContDiffOn ℝ 1 (fun p ↦ toEuclideanLin (rowProject (Y p)) (u p)) V := by
  have h₁ := Lift.Sample.height.contDiff.comp_contDiffOn hu
  have h₂ := Lift.Sample.foot.contDiff.comp_contDiffOn hu
  have h₃ := (Lift.Sample.height.contDiff.comp_contDiffOn hc)
  have h₄ := (Lift.Sample.foot.contDiff.comp_contDiffOn hc)
  have hv := (Cover.patchSplit m).symm.contDiff.comp_contDiffOn
    (((h₃.smul h₂).sub (h₁.smul h₄)).prodMk h₁)
  exact hv.congr (fun p _ ↦ rowProject_apply _ _)

#print axioms projected_regular

end DefinableGradient.Polar.Exclusion
