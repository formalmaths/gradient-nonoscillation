module

public import DefinableGradient.Examples
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # The flat class in Proposition 9.1 -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Smooth
open Real Polynomial
open scoped ContDiff

/-- Proposition 9.1 (prop:smooth-crossings, eq:flat-class).
Membership in W and the two polynomials representing f after inversion. -/
def FlatClass (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ∃ P Q : ℝ[X], ∀ x : ℝ, x ≠ 0 →
    f x⁻¹ = exp (-(x ^ 2)) * (P.eval x * sin x + Q.eval x * cos x)

/-- Proposition 9.1 (prop:smooth-crossings). Gaussian decay against
each power in the reciprocal variable on both sides of zero. -/
theorem gaussian_power (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x⁻¹ ^ n * exp (-(x⁻¹ ^ 2))) (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ ↦ ‖x⁻¹‖ ^ 2) (𝓝[≠] 0) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_inv_nhdsNE_zero_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) / 2)
    1 one_pos).comp ht).congr' ?_
  filter_upwards with x
  have hp : (‖x⁻¹‖ ^ 2) ^ ((n : ℝ) / 2) = ‖x⁻¹‖ ^ n := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat,
      show 2 * ((n : ℝ) / 2) = n by ring, Real.rpow_natCast]
  simp only [Function.comp_apply, hp, neg_one_mul, norm_mul, norm_pow]
  rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]

/-- Proposition 9.1 (prop:smooth-crossings). Extend the monomial limit
by addition and use the uniform bound on the trigonometric factor. -/
theorem gaussian_trig (P : ℝ[X]) (u : ℝ → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    Tendsto (fun x : ℝ ↦ P.eval x⁻¹ * exp (-(x⁻¹ ^ 2)) * u x⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [eval_add, add_mul, add_zero] using hP.add hQ
  | monomial n a =>
    have he := (gaussian_power n).const_mul a
    rw [mul_zero] at he
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp he)
    filter_upwards with x
    rw [eval_monomial, mul_assoc a, norm_mul _ (u _), Real.norm_eq_abs (u _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu _)

/-- Proposition 9.1 (prop:smooth-crossings). The
difference quotient at zero has an extra factor of X on each polynomial. -/
theorem FlatClass.center {f : ℝ → ℝ} (hf : FlatClass f) : HasDerivAt f 0 0 := by
  obtain ⟨h0, P, Q, h⟩ := hf
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht := (gaussian_trig (X * P) sin abs_sin_le_one).add
    (gaussian_trig (X * Q) cos abs_cos_le_one)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have he := h x⁻¹ (inv_ne_zero (show x ≠ 0 from hx))
  rw [inv_inv] at he
  simp only [zero_add, h0, sub_zero, smul_eq_mul, he, eval_mul, eval_X]
  ring

#print axioms FlatClass
#print axioms gaussian_power
#print axioms gaussian_trig
#print axioms FlatClass.center

end DefinableGradient.Examples.Smooth
