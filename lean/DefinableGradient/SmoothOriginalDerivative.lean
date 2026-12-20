module

public import DefinableGradient.SmoothOriginalClass

/-! # Closure under differentiation and infinite flatness -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Smooth
open Real Polynomial
open scoped ContDiff

/-- Proposition 9.1 (prop:smooth-crossings, eq:flat-class).
The reciprocal representation is smooth on D. -/
theorem FlatClass.off {f : ℝ → ℝ} (hf : FlatClass f) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨_, P, Q, h⟩ := hf
  have poly (p : ℝ[X]) : ContDiff ℝ ∞ (fun t ↦ p.eval t) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.add hq
    | monomial n a =>
      simpa only [eval_monomial, id_eq] using!
        (contDiff_const (c := a)).mul (contDiff_id (𝕜 := ℝ) (E := ℝ) (n := ∞) |>.pow n)
  have hi : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t⁻¹) x := contDiffAt_id.inv hx
  have hs := (hi.pow 2).neg.exp.mul ((((poly P).contDiffAt.comp x hi).mul hi.sin).add
    (((poly Q).contDiffAt.comp x hi).mul hi.cos))
  apply hs.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with t ht
  simpa only [inv_inv, Function.comp_apply] using h t⁻¹ (inv_ne_zero ht)

/-- Proposition 9.1 (prop:smooth-crossings). Combining the central
difference quotient with the punctured smoothness gives continuity. -/
theorem FlatClass.diff {f : ℝ → ℝ} (hf : FlatClass f) : Differentiable ℝ f := by
  intro x
  by_cases h : x = 0
  · subst x
    exact hf.center.differentiableAt
  · exact (hf.off h).differentiableAt (by simp)

/-- Proposition 9.1 (prop:smooth-crossings).
Differentiate f at the reciprocal by multiplying the derivative of
f ∘ inv by −x². The new coefficients are again polynomials. -/
theorem FlatClass.closed {f : ℝ → ℝ} (hf : FlatClass f) : FlatClass (deriv f) := by
  obtain ⟨P, Q, h⟩ := hf.2
  refine ⟨hf.center.deriv, -X ^ 2 * (derivative P - Q - 2 * X * P),
    -X ^ 2 * (P + derivative Q - 2 * X * Q), ?_⟩
  intro x hx
  have hg := ((((hasDerivAt_id' x).pow 2).neg.exp).mul
    (((P.hasDerivAt x).mul (hasDerivAt_sin x)).add
      ((Q.hasDerivAt x).mul (hasDerivAt_cos x))))
  have he : (f ∘ (fun t : ℝ ↦ t⁻¹)) =ᶠ[𝓝 x]
      (fun t ↦ exp (-(t ^ 2)) * (P.eval t * sin t + Q.eval t * cos t)) :=
    (eventually_ne_nhds hx).mono (fun t ht ↦ h t ht)
  have hc := (hf.diff x⁻¹).hasDerivAt.comp x (hasDerivAt_inv hx)
  have hu := hc.unique (hg.congr_of_eventuallyEq he)
  calc
    _ = -x ^ 2 * (deriv f x⁻¹ * -(x ^ 2)⁻¹) := by field_simp
    _ = _ := by
      rw [hu]
      simp only [eval_mul, eval_neg, eval_pow, eval_X, eval_sub, eval_add, eval_ofNat,
        Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
      ring

/-- Proposition 9.1 (prop:smooth-crossings). Iterate the closure
property for every finite order, including order zero. -/
theorem FlatClass.all_orders {f : ℝ → ℝ} (hf : FlatClass f) :
    ContDiff ℝ ∞ f ∧ ∀ n : ℕ, iteratedDeriv n f 0 = 0 := by
  constructor
  · apply contDiff_infty.mpr
    intro n
    induction n generalizing f with
    | zero => simpa only [Nat.cast_zero, contDiff_zero] using hf.diff.continuous
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      exact ⟨hf.diff, by simp, ih hf.closed⟩
  · intro n
    induction n generalizing f with
    | zero => simpa using hf.1
    | succ n ih => rw [iteratedDeriv_succ']; exact ih hf.closed

#print axioms FlatClass.off
#print axioms FlatClass.diff
#print axioms FlatClass.closed
#print axioms FlatClass.all_orders

end DefinableGradient.Examples.Smooth
