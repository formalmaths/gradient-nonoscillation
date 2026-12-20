module

public import DefinableGradient.CapObserveLimit

/-! # Spectral control of the minimizing vector -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

/-- Lemma 5.8 (lem:cap-controls, eq:cap-limit-lift). Test on the
difference itself and apply the spectral inequality from 5.6.
The first bound here is the stronger one proved in the last paragraph. -/
theorem metric_finish {y} (hy : y ∈ B.C.polarDomain)
    (w : Point μ) {p ζ : ℝ} (hp : 0 ≤ p) (hz : 0 < ζ)
    (L : Mat μ)
    (h : ∀ v : Point μ, B.L.a y * |⟪w,toEuclideanLin (B.L.gbar y) v⟫| ≤
      B.C.H⁻¹ * p * min (ζ * ‖v‖) (B.K₁ * ‖toEuclideanLin L v‖)) :
    1 ≤ B.K₁ ∧ B.L.a y * ‖w‖ ≤ ζ * p ∧
    ∀ v, B.L.a y * |⟪w,toEuclideanLin (B.L.gbar y) v⟫| ≤ B.K₁ * p * ‖toEuclideanLin L v‖ := by
  have hH := zero_lt_one.trans_le B.C.bounds.1
  have ha := (Polar.Comparison.radius_data B.C B.L).2.1 y hy
  have hk : 1 ≤ B.K₁ := by
    have h' := Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg B.C.m) :
      (1 : ℝ) ≤ B.C.m + 1)
    unfold Sections.K₁
    linarith
  refine ⟨hk,?_,fun v ↦ ?_⟩
  · by_cases hw : w = 0
    · rw [hw,norm_zero,mul_zero]
      exact mul_nonneg hz.le hp
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw)
    calc
      _ = B.L.a y * ‖w‖^2 := by rw [pow_two,mul_assoc]
      _ ≤ B.L.a y * (B.C.H * ⟪w,toEuclideanLin (B.L.gbar y) w⟫) :=
        mul_le_mul_of_nonneg_left (polar_spectral B.toBand hy w) ha.le
      _ ≤ B.C.H * (B.L.a y * |⟪w,toEuclideanLin (B.L.gbar y) w⟫|) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le) hH.le
      _ ≤ B.C.H * (B.C.H⁻¹ * p * (ζ * ‖w‖)) := mul_le_mul_of_nonneg_left
        ((h w).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))) hH.le
      _ = _ := by field_simp
  · refine (h v).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_)
    have h₁ : B.C.H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ B.C.bounds.1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hp)
      (mul_nonneg (zero_le_one.trans hk) (norm_nonneg _))).trans_eq (by ring)

#print axioms metric_finish

end DefinableGradient.Bands.Control
