module

public import DefinableGradient.CapDetectHessian
public import DefinableGradient.CapDetectLabelIdentity

/-! # Differentiate the raised gradient in the base -/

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
local notation "W₁" => (fun x ↦ D.trial x s)
local notation "R₁" => (fun x ↦ Lift.row D.R j x (D.trial x s))
local notation "γ₁" => (fun x ↦ deriv (fun r ↦ D.F (x,r)) s)
local notation "φ₁" => (fun x ↦ D.φ j x s)

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation).
The raised gradient is differentiable on the base. -/
theorem trial_diff (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) :
    DifferentiableAt ℝ W₁ y := by
  have hi : ContDiffOn ℝ 2 (fun z ↦ (D.L.gbar z)⁻¹) D.O :=
    ((contDiffOn_infty.mp (inverse_matrix_smooth m₀) 2).comp
      (Comparison.metric_smooth D.C D.L) (fun z hz ↦
        ((Comparison.metric_bounds D.C D.L).1 z hz).2)).mono fun _ h ↦ (D.base.2.2 h).1
  have hd := ((slice_smooth D hy hs).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  let T := (toDual ℝ (Point m₀)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (chartAction.differentiableAt.comp y
    ((hi.contDiffAt (D.base.2.1.mem_nhds hy)).differentiableAt (by norm_num))).clm_apply
      (T.differentiableAt.comp y hd)

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation).
Differentiate g W = grad F. Use Schwarz symmetry to put the
differentiating vector in the second slot. -/
theorem trial_derivative (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) (u z : Point m₀) :
    ⟪u,g₀ (fderiv ℝ W₁ y z)⟫ + ⟪u,toEuclideanLin (dg z) w₀⟫ =
      fderiv ℝ (fderiv ℝ F₀) y u z := by
  have ho := D.base.2.1.mem_nhds hy
  have hd := (((Comparison.metric_smooth D.C D.L).mono
    (show D.O ⊆ D.C.polarDomain from fun _ h ↦ (D.base.2.2 h).1)).contDiffAt ho).differentiableAt
    (by norm_num)
  have h := (chartAction.hasFDerivAt.comp y hd.hasFDerivAt).clm_apply
    (trial_diff D hy hs).hasFDerivAt
  have he : gradient F₀ =ᶠ[𝓝 y] (fun x ↦ chartAction (D.L.gbar x) (D.trial x s)) :=
    (D.base.2.1.eventually_mem hy).mono fun x hx ↦ (raise_id D hx _).symm
  have hf := slice_smooth D hy hs
  have hp := DiskMetric.hessian_pair hf u z
  rw [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe,
    (h.congr_of_eventuallyEq he).fderiv,(hf.isSymmSndFDerivAt (by norm_num)).eq z u] at hp
  rw [← inner_add_right]
  exact hp

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation).
The covariant derivative of W contracted against the row. -/
theorem covariant_trial (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) (z : Point m₀) :
    Hj (fderiv ℝ W₁ y z) + Hj (Γ₀ z w₀) = ⟪u₀,toEuclideanLin h₀ z⟫ := by
  have ho := (Square.domain D.toComparisonData hy).1
  have h := trial_derivative D ho hs u₀ z
  rw [compatibility D ho,trial_pair D ho,(raised D (j := j) hy).1,
    (raised D (j := j) hy).1] at h
  rw [contraction D ho hs]
  linarith only [h]

#print axioms trial_diff
#print axioms trial_derivative
#print axioms covariant_trial

end DefinableGradient.Bands.Detection
