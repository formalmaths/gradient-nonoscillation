module

public import DefinableGradient.FlatShearOriginalScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.5 (prop:flat-shear), the metric approaches identity to every order -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Flat
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {ρ : ℝ → ℝ} {v : Point 3 → Point 2} {x α : ℝ}

/-- Proposition 9.5 (prop:flat-shear, before eq:flat-order).
The exact decay estimate with q = p + 1 controls the shear by |x|^p
off the exceptional plane. -/
theorem shear_size (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    {p : ℝ} (hp : 0 ≤ p) (hx : x ≠ 0) (y : Point 2) :
    ‖v (triple x y)‖ ≤ ((p + 1) / Real.exp 1) ^ ((p + 1) / 2) * |x| ^ p := by
  have hx' := abs_pos.mpr hx
  have hd := decay hρ hx (show 0 < p + 1 by linarith)
  rw [Real.rpow_add_one hx'.ne'] at hd
  apply (scale hρ hv hx y).2.trans
  rw [← div_eq_inv_mul, div_le_iff₀ hx', mul_assoc]
  exact hd

/-- Proposition 9.5 (prop:flat-shear, before eq:flat-order).
With q = 1 the scale bound does not depend on x. -/
theorem unit_bound (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv0 : ∀ y, v (triple 0 y) = 0)
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (w : Point 3) : ‖v w‖ ≤ 1 := by
  obtain ⟨x, y, rfl⟩ := triple_cases w
  by_cases hx : x = 0
  · rw [hx, hv0, norm_zero]
    exact zero_le_one
  apply (shear_size hρ hv le_rfl hx y).trans
  rw [zero_add, Real.rpow_zero, mul_one]
  exact Real.rpow_le_one (by positivity) (div_le_one_of_le₀
    (Real.one_le_exp zero_le_one) (Real.exp_pos _).le) (by norm_num)

/-- Proposition 9.5 (prop:flat-shear, eq:flat-order).
Compare B(v) to B(0) by the shear difference formula. For p > 0 apply
the Gaussian estimate at q = p + 2. -/
theorem order_bound (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv0 : ∀ y, v (triple 0 y) = 0)
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    {p : ℝ} (hp : 0 < p) (w : Point 3) :
    ‖(B ∘ v) w - 1‖ ≤ 2 * ‖v w‖ ∧
      2 * ‖v w‖ ≤ 2 * ((p + 2) / Real.exp 1) ^ ((p + 2) / 2) * ‖w‖ ^ (p + 1) := by
  have he : B 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have h := ((shear_original _ _ _ _ shear_equations (v w)).2.2.1 0).2
  rw [he, norm_zero, add_zero, sub_zero] at h
  refine ⟨h.trans (mul_le_mul_of_nonneg_right (by linarith [unit_bound hρ hv0 hv w])
    (norm_nonneg _)), ?_⟩
  obtain ⟨x, y, rfl⟩ := triple_cases w
  by_cases hx : x = 0
  · rw [hx, hv0, norm_zero, mul_zero]
    positivity
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  have hs := shear_size hρ hv (show 0 ≤ p + 1 by positivity) hx y
  rw [show p + 1 + 1 = p + 2 by ring] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg x) (triple_bounds x y).1 (by positivity)) (by positivity))

/-- Proposition 9.5 (prop:flat-shear, part (iii)).
After dividing by ‖w‖^p the order estimate leaves a constant times
‖w‖. The squeeze theorem applies on the punctured neighborhood. -/
theorem flat_order (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv0 : ∀ y, v (triple 0 y) = 0)
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (p : ℝ) (hp : 0 < p) :
    Tendsto (fun w ↦ ‖w‖ ^ (-p) * ‖(B ∘ v) w - 1‖) (𝓝[≠] 0) (𝓝 0) := by
  let C := 2 * ((p + 2) / Real.exp 1) ^ ((p + 2) / 2)
  have ht : Tendsto (fun w : Point 3 ↦ C * ‖w‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).norm.const_mul C :
      Tendsto _ (𝓝[≠] (0 : Point 3)) _)
  apply squeeze_zero' (Eventually.of_forall fun w ↦ by positivity) _ ht
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hpw := norm_pos_iff.mpr (show w ≠ 0 from hw)
  obtain ⟨h₁, h₂⟩ := order_bound hρ hv0 hv hp w
  apply (mul_le_mul_of_nonneg_left (h₁.trans h₂)
    (Real.rpow_nonneg hpw.le (-p))).trans_eq
  rw [mul_left_comm, ← Real.rpow_add hpw, neg_add_cancel_left, Real.rpow_one]

#print axioms shear_size
#print axioms unit_bound
#print axioms order_bound
#print axioms flat_order

end DefinableGradient.Examples.Flat
