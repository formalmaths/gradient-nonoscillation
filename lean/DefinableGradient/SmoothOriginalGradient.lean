module

public import DefinableGradient.SmoothOriginalDef
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.Linarith

/-! # Minimum and inverse metric field on the graph -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Smooth
open Real Polynomial
open scoped ContDiff

/-- Proposition 9.1(i) (prop:smooth-crossings). Compute the gradient
and Hessian at every point and the whole minimum sublevel set. -/
theorem minimum {F : Point 2 → ℝ} (hf : ∀ w, F w = ‖w‖ ^ 2 / 2) :
    (∀ w, gradient F w = w) ∧
    (∀ w, HasFDerivAt (gradient F) (ContinuousLinearMap.id ℝ (Point 2)) w) ∧
    F ⁻¹' Iic (F 0) = {0} := by
  have hg : gradient F = id := by
    funext w
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have he : F = fun v ↦ (2 : ℝ)⁻¹ * ‖v‖ ^ 2 := by
      funext v
      rw [hf, div_eq_inv_mul]
    rw [he]
    convert (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (2 : ℝ)⁻¹ using 1
    apply ContinuousLinearMap.ext
    intro u
    simp [InnerProductSpace.toDual_apply_apply]
  refine ⟨congrFun hg, fun w ↦ by rw [hg]; exact hasFDerivAt_id w, ?_⟩
  ext w
  rw [mem_preimage, mem_Iic, hf, hf, norm_zero, mem_singleton_iff]
  constructor
  · intro hw
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    nlinarith
  · rintro rfl
    simp

variable {h c b : ℝ → ℝ}
  (data : ∀ x : ℝ, x ≠ 0 → h x = exp (-(x ^ 2)⁻¹) * sin x⁻¹ ∧
    c x = x⁻¹ * h x ∧ b x = deriv h x - c x)

include data

/-- Proposition 9.1(iii)(c) (prop:smooth-crossings, eq:flat-field).
The terms involving b cancel because x c(x) = h(x). -/
theorem field {F : Point 2 → ℝ} (hg : ∀ w, gradient F w = w)
    {B : ℝ → Mat 2} (hB : ∀ x, B x = !![1 - b x * c x, b x; b x, 1])
    {x : ℝ} (hx : 0 < x) :
    -Matrix.toEuclideanLin (B x) (gradient F (pair x (h x))) =
      pair (-x) (-x * deriv h x) := by
  have hc : x * c x = h x := by
    rw [(data x hx.ne').2.1, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
  have hb : b x + c x = deriv h x := by rw [(data x hx.ne').2.2, sub_add_cancel]
  rw [hg, hB, ← hb, ← hc]
  ext i
  fin_cases i <;> simp [pair] <;> ring

#print axioms minimum
#print axioms field

end DefinableGradient.Examples.Smooth
