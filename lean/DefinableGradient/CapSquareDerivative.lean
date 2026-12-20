module

public import DefinableGradient.CapSquareAbsorb

/-! # Control of the prescribed scalar derivative -/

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


/-- Lemma 5.12 (lem:cap-square, nri:cap:errors). Apply the two
bounds involving the observation matrix to the split velocity. -/
theorem derivative (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) (hS : 0 ≤ S)
    {Y : Point μ} (hY : ‖Y + v‖ ≤ D.Λ * S + D.Λ ^ 7 * D.b * S)
    (hv : ‖toEuclideanLin (D.R y) v‖ ≤ D.Λ ^ 4 * D.b * S) :
    D.L.a y * |fderiv ℝ D.u y Y| ≤ D.Λ ^ 4 * S := by
  have hl := (constants D).1
  have hΛ : 1 ≤ D.Λ := by linarith
  have hp := zero_le_one.trans hΛ
  obtain ⟨_,hr,hu,_⟩ := D.bounds y hy s hs Y
  have hu' : ‖toEuclideanLin (D.R y) (Y + v)‖ ≤ D.Λ * (D.Λ * S + D.Λ ^ 7 * D.b * S) :=
    (Freezing.action hr _).trans (mul_le_mul_of_nonneg_left hY hp)
  have hn := norm_sub_le (toEuclideanLin (D.R y) (Y + v)) (toEuclideanLin (D.R y) v)
  rw [← map_sub,add_sub_cancel_right] at hn
  have hs₁ (i : ℕ) (hi : i ≤ 15) : D.Λ ^ i * D.b * S ≤ S :=
    mul_le_of_le_one_left hS ((small_power D hi).trans (by norm_num))
  calc
    _ ≤ _ := hu.trans (mul_le_mul_of_nonneg_left (hn.trans (add_le_add hu' hv)) hp)
    _ ≤ D.Λ * (D.Λ * (D.Λ * S + S) + S) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hs₁ 7 (by decide))) hp)
        (hs₁ 4 (by decide))) hp
    _ ≤ _ := by
      have h : D.Λ * (D.Λ * (D.Λ + 1) + 1) ≤ D.Λ ^ 4 := by
        linarith only [le_self_pow₀ hΛ (by decide : (3:ℕ) ≠ 0),
          pow_le_pow_right₀ hΛ (by decide : 2 ≤ (3:ℕ)),
          mul_le_mul_of_nonneg_right hl (pow_nonneg hp 3),pow_nonneg hp 3]
      linarith only [mul_le_mul_of_nonneg_right h hS]

#print axioms derivative

end DefinableGradient.Bands.Square
