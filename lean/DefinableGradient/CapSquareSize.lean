module

public import DefinableGradient.CapSquareConstants

/-! # The square identity controls both angular terms and the displacement -/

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

/-- Lemma 5.12 (lem:cap-square, eq:cap-square). The spectral
inequality controls Δ and both angular terms have the factor t. -/
theorem sizes (hy : y ∈ D.B) (hS : 0 ≤ S)
    (he : S ^ 2 = ⟪D.vec y z - v, toEuclideanLin (D.L.gbar y) (D.vec y z - v)⟫ +
      D.L.a y ^ (-2 : ℤ) * (‖D.L.p (y, z)‖ ^ 2 + ‖w‖ ^ 2)) :
    ‖D.vec y z - v‖ ≤ D.Λ * S ∧ max ‖D.L.p (y,z)‖ ‖w‖ ≤ D.L.a y * S := by
  obtain ⟨_,hu,_,ha⟩ := domain D hy
  have hp := D.toCapData.metric_nonneg hu (D.vec y z - v)
  have hh := constants D
  have hΛ : 1 ≤ D.Λ := D.C.bounds.1.trans hh.2.1
  have hΛ' : 0 ≤ D.Λ := zero_le_one.trans hΛ
  have hc := polar_spectral D.toBand hu (D.vec y z - v)
  rw [_root_.zpow_neg,zpow_ofNat] at he
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg hΛ' hS)
    rw [mul_pow]
    have hg := hh.2.1.trans (le_self_pow₀ hΛ (by decide : (2 : ℕ) ≠ 0))
    exact hc.trans (mul_le_mul hg ((le_add_of_nonneg_right (by positivity)).trans_eq he.symm)
      hp (sq_nonneg _))
  · have hb : ‖D.L.p (y,z)‖^2 + ‖w‖^2 ≤ (D.L.a y * S)^2 := by
      rw [mul_pow,← inv_mul_le_iff₀ (pow_pos ha 2)]
      exact (le_add_of_nonneg_left hp).trans_eq he.symm
    have ht := mul_nonneg ha.le hS
    exact max_le (le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hb) ht)
      (le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hb) ht)

/-- Lemma 5.12 (lem:cap-square, eq:sphere-errors). Shift the polar
velocity by the prescribed base vector. -/
theorem velocity (hz : z ∈ D.cap ∩ D.dirs y) (hd : ‖D.vec y z - v‖ ≤ D.Λ * S) :
    D.L.Y (y,z) + v = -(D.vec y z - v) + D.L.ePar (y,z) ∧
    ‖D.L.Y (y,z) + v‖ ≤ D.Λ * S + (‖D.L.ePar (y,z)‖ + ‖D.L.ePerp (y,z)‖) := by
  have he : D.L.Y (y,z) = - D.vec y z + D.L.ePar (y,z) := (D.L.errors _ hz.2).1
  have hh : D.L.Y (y,z) + v = -(D.vec y z - v) + D.L.ePar (y,z) := by
    rw [he]
    abel
  refine ⟨hh,?_⟩
  rw [hh]
  exact (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le hd)
    (le_add_of_nonneg_right (norm_nonneg _)))

#print axioms sizes
#print axioms velocity

end DefinableGradient.Bands.Square
