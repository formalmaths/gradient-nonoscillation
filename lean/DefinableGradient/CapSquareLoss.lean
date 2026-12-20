module

public import DefinableGradient.CapSquareCancel

/-! # Cauchy–Schwarz and the quarter-square loss -/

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


/-- Lemma 5.12 (lem:cap-square, eq:cap-loss).
Apply Cauchy–Schwarz to the three remaining terms of the cancellation. -/
theorem loss {R : Matrix (Fin D.C.k) (Fin (D.C.m + 1)) ℝ} (hy : y ∈ D.B)
    (hz : z ∈ D.cap ∩ D.dirs y)
    (hS : 0 ≤ S) (hd : ‖D.vec y z - v‖ ≤ D.Λ * S)
    (hp : ‖D.L.p (y, z)‖ ≤ D.L.a y * S) (hw : ‖w‖ ≤ D.L.a y * S)
    (hr : ∀ c, ‖toEuclideanLin R c‖ ≤ D.Γ y s c)
    (hj : S ^ 2 ≤ 2 * (⟪D.vec y z - v, toEuclideanLin (D.L.gbar y) (D.vec y z)⟫ +
      D.L.a y ^ (-2 : ℤ) * ‖D.L.p (y, z)‖ ^ 2)) :
    D.rate y z - (⟪v, toEuclideanLin (D.L.gbar y) (D.L.Y (y, z))⟫ +
      ⟪w, toEuclideanLin R (D.L.Y (y, z))⟫) ≤
      -S ^ 2 / 2 + S * (D.Λ ^ 2 * (‖D.L.ePar (y, z)‖ + ‖D.L.ePerp (y, z)‖) +
        D.L.a y * D.Γ y s (D.L.Y (y, z))) := by
  obtain ⟨_,hu,_,ht⟩ := domain D hy
  have hΛ := (constants D).2.1
  have hl := D.C.bounds.1.trans hΛ
  have hl' := zero_le_one.trans hl
  have hm := ((le_max_left _ _).trans ((Comparison.metric_bounds D.C D.L).2 y hu)).trans hΛ
  have ha : ‖toEuclideanLin (D.L.gbar y) (D.L.ePar (y,z))‖ ≤ D.Λ * ‖D.L.ePar (y,z)‖ :=
    Freezing.action hm _
  have h₁ := (real_inner_le_norm _ _).trans
    (mul_le_mul hd ha (norm_nonneg _) (mul_nonneg hl' hS))
  have h₂ := mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg (D.L.ePerp (y,z))))) (inv_nonneg.mpr ht.le)
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul] at h₂
  have h₃ := (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hw (hr (D.L.Y (y,z))) (norm_nonneg _) (mul_nonneg ht.le hS)))
  have h₄ := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hl)
    (mul_nonneg hS (norm_nonneg (D.L.ePerp (y,z))))
  rw [cancel D hy hz]
  linarith only [hj,h₁,h₂,h₃,h₄]

/-- Lemma 5.12 (lem:cap-square, eq:cap-loss). Each error coefficient
in the last line contributes at most one eighth of S². -/
theorem quarter {θ γ : ℝ} (hS : 0 ≤ S)
    (hθ : θ ≤ D.Λ ^ 7 * D.b * S) (hγ : γ ≤ D.Λ ^ 6 * D.b * S) :
    -S ^ 2 / 2 + S * (D.Λ ^ 2 * θ + γ) ≤ -S ^ 2 / 4 := by
  have ha := mul_le_mul_of_nonneg_right (small_power D (i := 9) (by decide)) hS
  have hb := mul_le_mul_of_nonneg_right (small_power D (i := 6) (by decide)) hS
  have h : D.Λ ^ 2 * θ + γ ≤ S / 4 := by
    linarith only [ha,hb,hγ,mul_le_mul_of_nonneg_left hθ (sq_nonneg D.Λ)]
  linarith only [mul_le_mul_of_nonneg_left h hS]

#print axioms loss
#print axioms quarter

end DefinableGradient.Bands.Square
