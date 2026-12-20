module

public import DefinableGradient.CapDetectLabelTrial

/-! # The label identity for the scaled mixed covector -/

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

/-- Lemma 5.18 (nri:detect, eq:cap-row-label).
The label derivative of the energy is differentiable in the label. -/
theorem label_gamma_diff (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) :
    DifferentiableAt ℝ (deriv (fun r ↦ D.F (y,r))) s := by
  have h : ContDiffAt ℝ 2 (fun r ↦ D.F (y,r)) s :=
    (label_smooth D hy hs).comp s (contDiffAt_const.prodMk contDiffAt_id)
  exact ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (1 : ℝ))

/-- Lemma 5.18 (nri:detect, eq:cap-row-label).
The row ratio is differentiable since its denominator is positive. -/
theorem label_phi_diff (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) :
    DifferentiableAt ℝ (D.φ j y) s := by
  have ho := (Square.domain D.toComparisonData hy).1
  let R := (EuclideanSpace.proj j : Point m₀ →L[ℝ] ℝ).comp (chartAction (D.R y))
  have h := R.differentiableAt.comp s (label_trial_diff D ho hs)
  exact ((differentiableAt_const t₀).mul h).div
    (label_gamma_diff D ho hs) (D.derivatives y ho s hs).2.1.ne'

/-- Lemma 5.18 (nri:detect, eq:cap-row-label).
Multiply the label derivative of the prescribed row by t = a(y) and apply
the product rule to the product of the label derivative and the row ratio. -/
theorem label_identity (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) :
    ⟪D.mixed y s,u₀⟫ = γ₀ * deriv (D.φ j y) s +
      ζ₀ * deriv (deriv (fun r ↦ D.F (y,r))) s := by
  obtain ⟨ho,_,ht,_⟩ := Square.domain D.toComparisonData hy
  let R := (EuclideanSpace.proj j : Point m₀ →L[ℝ] ℝ).comp (chartAction (D.R y))
  have h := R.hasFDerivAt.comp_hasDerivAt s (label_trial_diff D ho hs).hasDerivAt
  have hp := (label_phi_diff D (j := j) hy hs).hasDerivAt.mul
    (label_gamma_diff D ho hs).hasDerivAt
  have he : (fun r ↦ t₀ * R (D.trial y r)) =ᶠ[𝓝 s]
      (D.φ j y * deriv (fun r ↦ D.F (y,r))) := by
    filter_upwards [isOpen_Ioo.eventually_mem hs] with r hr
    exact (div_mul_cancel₀ _ (D.derivatives y ho r hr).2.1.ne').symm
  have hr := (h.const_mul t₀).unique (hp.congr_of_eventuallyEq he)
  rw [ComparisonData.mixed,real_inner_smul_left,inner_gradient_left,
    ← row_label_derivative D hy hs,← ht,mul_comm γ₀]
  exact hr

#print axioms label_gamma_diff
#print axioms label_phi_diff
#print axioms label_identity

end DefinableGradient.Bands.Detection
