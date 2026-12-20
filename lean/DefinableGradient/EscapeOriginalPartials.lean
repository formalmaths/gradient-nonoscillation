module

public import DefinableGradient.EscapeOriginalScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Both partial derivatives in the rescaled coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

variable {k l : ℕ} {A : Mat 2} {s : ℝ → ℝ} {d : Point 3 → ℝ} {v : Point 3 → Point 2}
    {M : Point 3 → Mat 3}

/-- Proposition 9.6 (prop:metric), eq:escape-partials. The logarithmic
derivative of a positive power of s is kx/s². -/
theorem power_deriv (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (hk : 0 < k) (x : ℝ) :
    HasDerivAt (fun t ↦ s t ^ k)
      ((k : ℝ) * x * (s x ^ 2)⁻¹ * s x ^ k) x := by
  obtain ⟨_,h1,_,hd⟩ := root_scale hs x
  have hp := zero_lt_one.trans_le h1
  convert hd.pow k using 1
  rw [show s x ^ k = s x ^ (k-1) * s x by rw [← pow_succ,Nat.sub_add_cancel hk]]
  field_simp

#print axioms power_deriv

/-- Proposition 9.6 (prop:metric), eq:escape-partials. Differentiate
the reciprocal power of s. -/
theorem inverse_power_deriv (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (hk : 0 < k) (x : ℝ) :
    HasDerivAt (fun t ↦ (s t ^ k)⁻¹)
      (-(k : ℝ) * x * (s x ^ 2)⁻¹ * (s x ^ k)⁻¹) x := by
  have hp := zero_lt_one.trans_le (root_scale hs x).2.1
  convert (power_deriv hs hk x).inv (pow_ne_zero _ hp.ne') using 1
  field_simp

#print axioms inverse_power_deriv

/-- Proposition 9.6 (prop:metric), eq:escape-partials. Compute ∂ₓv
using the derivative of Z and the product rule at r = s(x). -/
theorem dx (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (hk : 0 < k) (hl : 0 < l)
    (hv : ∀ x y, d (triple x y) =
    (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k * ‖y‖ ^ 2) ^ l ∧
    v (triple x y) = ((2 : ℝ) ^ l * x * (d (triple x y))⁻¹) • act A y) (x : ℝ) (y : Point 2) :
    let r := s x
    let p := x^2 * (r^2)⁻¹
    let z := r ^ k • y
    HasDerivAt (fun t ↦ v (triple t y))
      ((r ^ (k+2))⁻¹ • ((1 - ((k : ℝ) + 2) * p) • profile l A z +
        ((k : ℝ) * p) • fderiv ℝ (profile l A) z z)) x := by
  intro r p z
  have hZ : HasDerivAt (fun t ↦ s t ^ k • y) (((k : ℝ) * x * (r^2)⁻¹) • z) x := by
    unfold z
    rw [smul_smul]
    exact (power_deriv hs hk x).smul_const y
  have hH := (profile_deriv hl A z).1.hasFDerivAt.comp_hasDerivAt x hZ
  have ht := (hasDerivAt_id' x).mul (inverse_power_deriv hs (show 0 < k+2 by omega) x)
  have h := ht.smul hH
  apply HasDerivAt.congr_of_eventuallyEq _ (Eventually.of_forall
    (fun t ↦ (scale hs hv t y).1))
  convert h using 1
  · rfl
  simp only [Function.comp_apply, Pi.mul_apply,map_smul, Nat.cast_add, Nat.cast_ofNat]
  unfold p z r
  module

#print axioms dx

/-- Proposition 9.6 (prop:metric), eq:escape-partials. Differentiate
Z in the planar directions and cancel the common powers of s. -/
theorem dy (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (hl : 0 < l)
    (hv : ∀ x y, d (triple x y) =
    (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k * ‖y‖ ^ 2) ^ l ∧
    v (triple x y) = ((2 : ℝ) ^ l * x * (d (triple x y))⁻¹) • act A y) (x : ℝ) (y : Point 2) :
    let r := s x
    let z := r ^ k • y
    HasFDerivAt (fun u ↦ v (triple x u))
      ((x * (r ^ 2)⁻¹) • fderiv ℝ (profile l A) z) y := by
  intro r z
  have hp : 0 < r := zero_lt_one.trans_le (root_scale hs x).2.1
  have h := ((profile_deriv hl A z).1.hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (r ^ k))).const_smul (x * (r ^ (k+2))⁻¹)
  have he : x * (r ^ (k+2))⁻¹ * r ^ k = x * (r ^ 2)⁻¹ := by rw [pow_add]; field_simp
  rw [← he, mul_smul]
  apply HasFDerivAt.congr_of_eventuallyEq _ (Eventually.of_forall
    (fun u ↦ (scale hs hv x u).1))
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro b
  change _ = (x * (r ^ (k+2))⁻¹) • fderiv ℝ (profile l A) z (r ^ k • b)
  rw [map_smul]
  rfl

#print axioms dy

end DefinableGradient.Examples.Escape
