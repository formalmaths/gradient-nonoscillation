module

public import DefinableGradient.CapDetectLabelMixed

/-! # Differentiate the prescribed gradient with respect to the label -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Detection
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar WithLp InnerProductSpace
variable (D : HessianData) {y : Point (D.C.m + 1)} {s : ℝ} {j : Fin (D.C.m + 1)}
local notation "m₀" => D.C.m + 1
local notation "G₀" => D.L.gbar y
local notation "g₀" => toEuclideanLin (D.L.gbar y)
local notation "t₀" => D.L.a y
local notation "γ₀" => deriv (fun r ↦ D.F (y,r)) s
local notation "ζ₀" => D.φ j y s
local notation "w₀" => D.trial y s
local notation "e₀" => (EuclideanSpace.single (Fin.last D.C.m) (1 : ℝ) : Point m₀)
local notation "H₀" => toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)
local notation "u₀" => toEuclideanLin G₀⁻¹ (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1))
local notation "v₀" => (D.φ j y s)⁻¹ • (toEuclideanLin G₀⁻¹
  (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)))
local notation "d₀" => fderiv ℝ (fun x ↦ D.F (x,s)) y e₀
local notation "Hj" => Lift.row D.R j y
local notation "∇H" => dualRow D.L.gbar D.R j y
local notation "Γ₀" => Lift.correction D.L.gbar y
local notation "F₀" => (fun x ↦ D.F (x,s))
local notation "h₀" => hessian D.L.gbar (fun x ↦ D.F (x,s)) y
local notation "dg" => fderiv ℝ D.L.gbar y

/-- Lemma 5.18 (nri:detect, eq:cap-row-label-derivative).
At fixed base, the prescribed gradient is differentiable in the label. -/
theorem label_trial_diff (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) :
    DifferentiableAt ℝ (D.trial y) s := by
  have hd := ((label_smooth D hy hs).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  let L := ContinuousLinearMap.inl ℝ (Point m₀) ℝ
  have hh : DifferentiableAt ℝ (fun r ↦ (fderiv ℝ D.F (y,r)).comp L) s :=
    (hd.comp s ((differentiableAt_const y).prodMk differentiableAt_id)).clm_comp
      (differentiableAt_const L)
  have he : (fun r ↦ fderiv ℝ (fun z ↦ D.F (z,r)) y) =ᶠ[𝓝 s]
      (fun r ↦ (fderiv ℝ D.F (y,r)).comp L) := by
    filter_upwards [isOpen_Ioo.eventually_mem hs] with r hr
    exact ContinuousLinearMap.ext fun v ↦
      (Levels.EnergyBands.at_fixed ((label_smooth D hy hr).differentiableAt (by norm_num)) v).symm
  let T := (toDual ℝ (Point m₀)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (chartAction G₀⁻¹).differentiableAt.comp s
    (T.differentiableAt.comp s (hh.congr_of_eventuallyEq he))

/-- Lemma 5.18 (nri:detect, eq:cap-row-label-derivative).
Apply the fixed row to the differentiated gradient relation. Its raised vector
tests the mixed derivative, with the two partial derivatives interchanged. -/
theorem row_label_derivative (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) :
    Hj (deriv (D.trial y) s) = fderiv ℝ (fun z ↦ deriv (fun r ↦ D.F (z,r)) s) y u₀ := by
  have ho := (Square.domain D.toComparisonData hy).1
  let R := (EuclideanSpace.proj j : Point m₀ →L[ℝ] ℝ).comp (chartAction (D.R y))
  have h := R.hasFDerivAt.comp_hasDerivAt s (label_trial_diff D ho hs).hasDerivAt
  refine h.unique ((mixed_partials D ho hs u₀).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ ?_))
  change Hj (D.trial y r) = fderiv ℝ (fun x ↦ D.F (x,r)) y u₀
  rw [← (raised D (j := j) hy).1,ComparisonData.trial,raise_id D ho,
    real_inner_comm,inner_gradient_left]

#print axioms label_trial_diff
#print axioms row_label_derivative

end DefinableGradient.Bands.Detection
