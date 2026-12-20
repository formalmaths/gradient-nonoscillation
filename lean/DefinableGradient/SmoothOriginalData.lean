module

public import DefinableGradient.SmoothOriginalDerivative

/-! # The three flat coefficients of the crossing example -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Smooth
open Real Polynomial
open scoped ContDiff

variable {h c b : ℝ → ℝ}
  (data : ∀ x : ℝ, x ≠ 0 → h x = exp (-(x ^ 2)⁻¹) * sin x⁻¹ ∧
    c x = x⁻¹ * h x ∧ b x = deriv h x - c x)

include data

/-- Proposition 9.1 (prop:smooth-crossings, eq:flat-b). Differentiate
g and the sine factor on D before subtracting c. -/
theorem coeff {x : ℝ} (hx : x ≠ 0) :
    b x = exp (-(x ^ 2)⁻¹) *
      ((2 * x⁻¹ ^ 3 - x⁻¹) * sin x⁻¹ - x⁻¹ ^ 2 * cos x⁻¹) := by
  have hg : HasDerivAt (fun s : ℝ ↦ exp (-(s ^ 2)⁻¹))
      (2 * x⁻¹ ^ 3 * exp (-(x ^ 2)⁻¹)) x := by
    convert (((hasDerivAt_id' x).pow 2).inv (pow_ne_zero 2 hx)).neg.exp using 1
    simp only [Pi.neg_apply, Pi.inv_apply, Pi.pow_apply]
    field_simp
    ring
  have hd := hg.mul (hasDerivAt_inv hx).sin
  have he : h =ᶠ[𝓝 x] (fun s ↦ exp (-(s ^ 2)⁻¹) * sin s⁻¹) :=
    (eventually_ne_nhds hx).mono (fun s hs ↦ (data s hs).1)
  rw [(data x hx).2.2, (hd.congr_of_eventuallyEq he).deriv, (data x hx).2.1, (data x hx).1]
  simp only [inv_pow]
  ring

/-- Proposition 9.1(ii) (prop:smooth-crossings). Exhibit both
polynomials for each of the three functions and iterate the class lemma. -/
theorem data_flat (hh : h 0 = 0) (hc : c 0 = 0) (hb : b 0 = 0) :
    ∀ f ∈ ({h, c, b} : Set (ℝ → ℝ)), ContDiff ℝ ∞ f ∧ ∀ n : ℕ, iteratedDeriv n f 0 = 0 := by
  rintro f hf
  apply FlatClass.all_orders
  rcases hf with rfl|rfl|hf
  · refine ⟨hh, 1, 0, fun x hx ↦ ?_⟩
    simp [(data x⁻¹ (inv_ne_zero hx)).1, inv_pow]
  · refine ⟨hc, X, 0, fun x hx ↦ ?_⟩
    obtain ⟨h1, h2, _⟩ := data x⁻¹ (inv_ne_zero hx)
    simp [h2, h1, inv_pow]
    ring
  · obtain rfl : f = b := hf
    refine ⟨hb, 2 * X ^ 3 - X, -X ^ 2, fun x hx ↦ ?_⟩
    rw [coeff data (inv_ne_zero hx)]
    simp [inv_pow]
    ring

#print axioms coeff
#print axioms data_flat

end DefinableGradient.Examples.Smooth
