module

public import DefinableGradient.FlatShearOriginalLongitudinal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.5 (prop:flat-shear), the transverse and logarithmic moduli -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Flat
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {ρ : ℝ → ℝ} {v : Point 3 → Point 2} {x α : ℝ}

/-- Proposition 9.5 (prop:flat-shear, eq:flat-transverse).
Take the better of the pointwise and differential bounds. Interpolate
and use the second Gaussian maximum, with q = 1 and r = 1 − α. -/
theorem transverse (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (ha : α ∈ Ioo (0 : ℝ) 1) (hx : x ≠ 0) (y z : Point 2) :
    ‖v (triple x y) - v (triple x z)‖ ≤ 2 * |x|⁻¹ * min (ρ x) ‖y - z‖ ∧
    2 * |x|⁻¹ * min (ρ x) ‖y - z‖ ≤ 2 * |x|⁻¹ * (ρ x) ^ (1 - α) * ‖y - z‖ ^ α ∧
    2 * |x|⁻¹ * (ρ x) ^ (1 - α) * ‖y - z‖ ^ α ≤
      (2 * (Real.exp 1 * (1 - α)) ^ (-(1 : ℝ) / 2)) * ‖y - z‖ ^ α := by
  have hp := abs_pos.mpr hx
  have hr : 0 < ρ x := by rw [hρ _ hx]; exact Real.exp_pos _
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * |x|⁻¹)]
    apply le_min
    · rw [mul_assoc, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (scale hρ hv hx y).2 (scale hρ hv hx z).2)
    · exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
        (fun t _ ↦ (partial_y hρ hv hx t).1) (fun t _ ↦ (partial_y hρ hv hx t).2)
        (mem_univ z) (mem_univ y)
  · rw [mul_assoc (2 * |x|⁻¹)]
    exact mul_le_mul_of_nonneg_left (shear_interpolate ha hr.le (norm_nonneg _)) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    have hat := sub_pos.mpr ha.2
    have h := (gaussian one_pos (sub_pos.mpr ha.2)).2
      (mem_image_of_mem _ (show |x|⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.mpr hp))
    rw [Real.rpow_one, inv_pow, sq_abs, one_div, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← neg_div] at h
    rw [hρ _ hx, ← Real.exp_mul, show -(x ^ 2)⁻¹ / 2 * (1 - α) =
      -((1 - α) * (x ^ 2)⁻¹) / 2 by ring]
    exact h

/-- Proposition 9.5 (prop:flat-shear, immediately after eq:flat-transverse).
For separation h < 1/e, optimize the exponent. This is the additional
logarithmic inequality asserted in the proof. -/
theorem logarithmic (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (hx : x ≠ 0) (y z : Point 2) {h : ℝ} (hh : h ∈ Ioo 0 (Real.exp 1)⁻¹)
    (hyz : ‖y - z‖ = h) :
    ‖v (triple x y) - v (triple x z)‖ ≤ 2 * h * (2 * Real.log (1 / h)) ^ ((1 : ℝ) / 2) := by
  let L := 2 * Real.log (1 / h)
  have hp : 0 < h := hh.1
  have hL : 1 < L := by
    have h₁ := Real.log_lt_log hp hh.2
    rw [Real.log_inv, Real.log_exp] at h₁
    unfold L
    rw [one_div, Real.log_inv]
    linarith
  have hl : 0 < L := zero_lt_one.trans hL
  have ha : 1 - L⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hL), sub_lt_self _ (by positivity)⟩
  have he : h ^ (-L⁻¹) = Real.exp (1 / 2) := by
    rw [Real.rpow_def_of_pos hp]
    congr 1
    have ht : L = -(2 * Real.log h) := by simp [L]
    rw [mul_neg, ← div_eq_mul_inv, ← neg_div, div_eq_iff hl.ne', ht]
    ring
  obtain ⟨h₁, h₂, h₃⟩ := transverse hρ hv ha hx y z
  apply (h₁.trans (h₂.trans h₃)).trans_eq
  rw [hyz, sub_sub_cancel, Real.rpow_sub hp, Real.rpow_one, div_eq_mul_inv h,
    ← Real.rpow_neg hp.le, he, Real.mul_rpow (Real.exp_pos _).le (inv_nonneg.mpr hl.le),
    Real.inv_rpow hl.le, ← Real.rpow_neg hl.le, ← Real.exp_mul, one_mul, neg_div, neg_neg,
    Real.exp_neg]
  change _ = 2 * h * L ^ ((1 : ℝ) / 2)
  field_simp

#print axioms transverse
#print axioms logarithmic

end DefinableGradient.Examples.Flat
