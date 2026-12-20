module

public import DefinableGradient.CapSpeedVelocity

/-! # Strict separation of the speed coefficients -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Speed
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s : ℝ}
  {z : Point D.C.k}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "v₀" => D.V (y,s)
local notation "π₀" => ‖D.L.p (y,z)‖
local notation "w₀" => ‖D.P (y,s)‖
local notation "δ₀" => (D.vec y z - D.V (y,s))
local notation "γ₀" => (‖D.L.p (y,z)‖ + ‖D.P (y,s)‖)
local notation "g₀" => toEuclideanLin (D.L.gbar y)
local notation "t₀" => D.L.a y
local notation "L₀" => toEuclideanLin (D.R y)
local notation "Y₀" => D.L.Y (y,z)

/-- Lemma 5.14 (nri:speed, eq:cap-speeds).
The two speed coefficients are strictly separated for Λ ≥ 8 and b = Λ⁻¹⁶. -/
theorem separation :
    D.Λ * (2 * D.Λ ^ 4 + 3 * D.Λ ^ 2 + 4 * D.Λ ^ 8) * D.b ≤ D.Λ ^ 10 * D.b ∧
    D.Λ ^ 10 * D.b < 1 - 4 * D.Λ ^ 7 * D.b := by
  have hc := Square.constants D
  have hl := D.C.bounds.1.trans hc.2.1
  have hp := zero_le_one.trans hl
  constructor
  · apply mul_le_mul_of_nonneg_right _ hc.2.2.2.2.2.le
    have h₁ := mul_le_mul_of_nonneg_right hc.1 (pow_nonneg hp 5)
    have h₂ := mul_le_mul_of_nonneg_right hc.1 (pow_nonneg hp 9)
    linarith only [h₁,h₂,pow_le_pow_right₀ hl (by decide : (3:ℕ) ≤ 5),
      pow_le_pow_right₀ hl (by decide : (6:ℕ) ≤ 9),pow_nonneg hp 5,pow_nonneg hp 9]
  · linarith only [Square.small_power D (i := 7) (by decide),
      Square.small_power D (i := 10) (by decide)]

#print axioms separation

end DefinableGradient.Bands.Speed
