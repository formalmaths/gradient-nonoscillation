module

public import DefinableGradient.CapSquareSize

/-! # The shifted velocity in the derivative maximum -/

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

/-- Lemma 5.12 (lem:cap-square, eq:cap-trial). Divide by the positive
radius after using the estimate for w. -/
theorem trial_bound (hy : y ∈ D.B)
    (hv : D.L.a y * ‖toEuclideanLin (D.R y) v‖ ≤ D.Λ ^ 4 * D.b * ‖w‖)
    (hw : ‖w‖ ≤ D.L.a y * S) :
    ‖toEuclideanLin (D.R y) v‖ ≤ D.Λ ^ 4 * D.b * S := by
  have hb := (constants D).2.2.2.2.2
  apply le_of_mul_le_mul_left _ (domain D hy).2.2.2
  exact hv.trans ((mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ D.Λ ^ 4 * D.b)).trans_eq
    (by ring))

/-- Lemma 5.12 (lem:cap-square, eq:cap-absorb). Use different
sides of the minimum on -v and Y+v in the triangle inequality. -/
theorem shifted (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) (hS : 0 ≤ S)
    {Y : Point μ} {θ : ℝ} (hY : ‖Y + v‖ ≤ D.Λ * S + θ)
    (hv : ‖toEuclideanLin (D.R y) v‖ ≤ D.Λ ^ 4 * D.b * S) :
    D.L.a y * D.Γ y s Y ≤ 2 * D.Λ ^ 5 * D.b * S + D.b * θ := by
  have ha := (domain D hy).2.2.2
  have h := constants D
  have hb := h.2.2.2.2.2
  have hΛ : 1 ≤ D.Λ := D.C.bounds.1.trans h.2.1
  have hl := zero_le_one.trans hΛ
  have hu := (D.bounds y hy s hs (-v)).2.2.2.trans (min_le_right _ _)
  rw [map_neg,norm_neg] at hu
  have hw := (D.bounds y hy s hs (Y+v)).2.2.2.trans (min_le_left _ _)
  have he := gamma_add D y s (-v) (Y+v)
  rw [← add_assoc, neg_add_cancel_comm] at he
  calc
    _ ≤ D.L.a y * (D.Γ y s (-v) + D.Γ y s (Y+v)) := mul_le_mul_of_nonneg_left he ha.le
    _ ≤ D.Λ ^ 5 * D.b * S + D.b * (D.Λ * S + θ) := by
      rw [mul_add]
      exact add_le_add (hu.trans ((mul_le_mul_of_nonneg_left hv hl).trans_eq (by ring)))
        (hw.trans (mul_le_mul_of_nonneg_left hY hb.le))
    _ ≤ _ := by
      have hpow := le_self_pow₀ hΛ (by decide : (5 : ℕ) ≠ 0)
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hb.le) hS]

#print axioms trial_bound
#print axioms shifted

end DefinableGradient.Bands.Square
