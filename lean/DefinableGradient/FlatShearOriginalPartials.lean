module

public import DefinableGradient.FlatShearOriginalOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.5 (prop:flat-shear), partial derivatives of the shear -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Flat
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {ρ : ℝ → ℝ} {v : Point 3 → Point 2} {x α : ℝ}

/-- Proposition 9.5 (prop:flat-shear, before eq:flat-partials).
Differentiate ρ on the punctured line. -/
theorem rho_deriv (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2)) (hx : x ≠ 0) :
    HasDerivAt ρ ((x ^ 3)⁻¹ * ρ x) x := by
  have h := (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)).neg.div_const 2).exp
  have h' := h.congr_of_eventuallyEq (f₁ := ρ)
    (eventually_of_mem (eventually_ne_nhds hx) fun s hs ↦ hρ s hs)
  convert h' using 1
  rw [hρ _ hx]
  norm_num
  field_simp

/-- Proposition 9.5 (prop:flat-shear, eq:flat-partials).
Use the product and chain rules on x⁻¹ρ(x)H(ρ(x)⁻¹ y) and bound H and
its radial derivative by Lemma 9.3(iv). -/
theorem partial_x (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (hx : x ≠ 0) (y : Point 2) :
    DifferentiableAt ℝ (fun s ↦ v (triple s y)) x ∧
      ‖deriv (fun s ↦ v (triple s y)) x‖ ≤ (2 * (x ^ 4)⁻¹ + (x ^ 2)⁻¹) * ρ x := by
  let z := (ρ x)⁻¹ • y
  have hr : 0 < ρ x := by rw [hρ _ hx]; exact Real.exp_pos _
  have hρ' := rho_deriv hρ hx
  have harg : HasDerivAt (fun s ↦ (ρ s)⁻¹ • y) ((-(x ^ 3)⁻¹) • z) x := by
    have h := (hρ'.inv hr.ne').smul_const y
    unfold z
    rw [smul_smul, show -(x ^ 3)⁻¹ * (ρ x)⁻¹ =
      -((x ^ 3)⁻¹ * ρ x) / (ρ x)^2 by field_simp]
    exact h
  have hfac : HasDerivAt (fun s ↦ s⁻¹ * ρ s)
      (((x ^ 4)⁻¹ - (x ^ 2)⁻¹) * ρ x) x := by
    convert ((hasDerivAt_inv hx).mul hρ') using 1
    field_simp
    ring
  have hH := (profile_smooth z).hasFDerivAt.comp_hasDerivAt x harg
  have hc := hfac.smul hH
  rw [map_smul, smul_smul, show x⁻¹ * ρ x * -(x ^ 3)⁻¹ = -((x ^ 4)⁻¹ * ρ x)
    by field_simp] at hc
  have h := hc.congr_of_eventuallyEq (f₁ := fun s ↦ v (triple s y))
    (eventually_of_mem (eventually_ne_nhds hx) fun s hs ↦ (scale hρ hv hs y).1)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.deriv]
  obtain ⟨h₁, _, h₂⟩ := profile_bounds_original z
  apply (norm_add_le _ _).trans
  have hp : 0 ≤ (x ^ 4)⁻¹ := by positivity
  have hp' : 0 ≤ (x ^ 2)⁻¹ := by positivity
  rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (mul_nonneg hp hr.le),
    norm_mul, Real.norm_of_nonneg hr.le]
  have h₃ := norm_sub_le ((x ^ 4)⁻¹) ((x ^ 2)⁻¹)
  rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg hp'] at h₃
  calc
    _ ≤ (x ^ 4)⁻¹ * ρ x * 1 + ((x ^ 4)⁻¹ + (x ^ 2)⁻¹) * ρ x * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_right h₃ hr.le) h₁ (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Proposition 9.5 (prop:flat-shear, eq:flat-partials).
The two factors of ρ cancel in the transverse derivative. -/
theorem partial_y (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (hx : x ≠ 0) (y : Point 2) :
    DifferentiableAt ℝ (fun s ↦ v (triple x s)) y ∧
    ‖fderiv ℝ (fun s ↦ v (triple x s)) y‖ ≤ 2 * |x|⁻¹ := by
  let z := (ρ x)⁻¹ • y
  have hr : 0 < ρ x := by rw [hρ _ hx]; exact Real.exp_pos _
  have h := ((profile_smooth z).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (ρ x)⁻¹)).const_smul (x⁻¹ * ρ x)
  have hder : HasFDerivAt (fun s ↦ v (triple x s)) (x⁻¹ • fderiv ℝ H z) y := by
    have hmap : x⁻¹ • fderiv ℝ H z =
        (x⁻¹ * ρ x) • (fderiv ℝ H z).comp ((ρ x)⁻¹ • ContinuousLinearMap.id ℝ (Point 2)) := by
      apply ContinuousLinearMap.ext
      intro s
      change x⁻¹ • fderiv ℝ H z s = (x⁻¹ * ρ x) • fderiv ℝ H z ((ρ x)⁻¹ • s)
      rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    rw [hmap]
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall (fun s ↦ (scale hρ hv hx s).1)
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.fderiv, norm_smul, Real.norm_eq_abs, abs_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (profile_bounds_original _).2.1 (by positivity)

#print axioms rho_deriv
#print axioms partial_x
#print axioms partial_y

end DefinableGradient.Examples.Flat
