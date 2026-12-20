module

public import DefinableGradient.CapSquareGamma

/-! # Constants and radii on the comparison region -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Square
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s S : ℝ}
  {z w : Point D.C.k} {v : Point (D.C.m + 1)}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val

/-- Lemma 5.12 (lem:cap-square). The lower bounds supplied by the
maximum in Setting 5.11, and positivity of b. -/
theorem constants :
    8 ≤ D.Λ ∧ D.C.H ≤ D.Λ ∧ D.κ ≤ D.Λ ∧ 2 * (κ₀ : ℝ) ≤ D.Λ ∧
      D.K₁ ≤ D.Λ ∧ 0 < D.b := by
  have h : max 8 (max D.C.H (max D.κ (max (2 * (κ₀ : ℝ)) D.K₁))) ≤ D.Λ :=
    D.constants.2.1.ge
  simp only [max_le_iff] at h
  have hp : 0 < D.Λ := by linarith [h.1]
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,
    D.constants.2.2.symm ▸ zpow_pos hp _⟩

/-- Lemma 5.12 (lem:cap-square). Use b = Λ⁻¹⁶ for the small
coefficients in the absorption and the final loss estimate. -/
theorem small_power {i : ℕ} (hi : i ≤ 15) : D.Λ^i * D.b ≤ 1/8 := by
  have h := (constants D).1
  have hp : 0 < D.Λ := by linarith
  rw [D.constants.2.2,_root_.zpow_neg,zpow_ofNat,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ ≤ D.Λ^15 * D.Λ := mul_le_mul (pow_le_pow_right₀ (by linarith : 1 ≤ D.Λ) hi)
      h (by norm_num) (by positivity)
    _ = _ := (pow_succ _ _).symm

/-- Lemma 5.12 (lem:cap-square). A base in the testing region
belongs to O and has positive radius equal to its last coordinate. -/
theorem domain (hy : y ∈ D.B) :
    y ∈ D.O ∧ y ∈ D.C.polarDomain ∧ D.L.a y = Lift.last y ∧ 0 < D.L.a y := by
  have ho := D.restriction.2.2.1 (D.regularity.1 (D.regularity.2.2.2.1 hy))
  have hu := (D.base.2.2 ho).1
  exact ⟨ho,hu,D.L.radius y hu,(Polar.Comparison.radius_data D.C D.L).2.1 y hu⟩

#print axioms constants
#print axioms small_power
#print axioms domain

end DefinableGradient.Bands.Square
