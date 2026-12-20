module

public import DefinableGradient.CapSignCost

/-! # Strict loss relative to all entries of the derivative maximum -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Downward
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s : ℝ}
  {z : Point D.C.k}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "∂s" => deriv (fun r ↦ D.F (y,r)) s
local notation "Jσ" => jacobian (fun x ↦ D.σ (x,s)) y

/-- Lemma 5.13 (nri:cap:sign, eq:cap-label-loss).
Multiply Γ and the scaled radial speed by the positive label slope.
The first bound is strict since S is positive and Λ⁷b ≤ 1/8. -/
theorem strict_loss {S d t l g u : ℝ} (hS : 0 < S)
    (hd : 0 < d) (he : d ≤ D.Λ * (t * S))
    (hl : d * l ≤ -S ^ 2 / 4) (h₀ : 0 ≤ g) (hg : t * g ≤ D.Λ ^ 6 * D.b * S)
    (hu : t * |u| ≤ D.Λ ^ 4 * S) :
    l < -g ∧ (4 * D.Λ ^ 5)⁻¹ * |u| ≤ -l := by
  have hp := zero_lt_one.trans_le (D.C.bounds.1.trans (Square.constants D).2.1)
  have hq := mul_pos hp hS
  constructor
  · have h : d * g < S ^ 2 / 4 := by
      calc
        _ ≤ D.Λ * (t * S) * g := mul_le_mul_of_nonneg_right he h₀
        _ = D.Λ * S * (t * g) := by ring
        _ ≤ D.Λ * S * (D.Λ ^ 6 * D.b * S) := mul_le_mul_of_nonneg_left hg hq.le
        _ < _ := by
          have ha : D.Λ ^ 7 * D.b < 1 / 4 :=
            (Square.small_power D (by decide)).trans_lt (by norm_num)
          linarith only [mul_lt_mul_of_pos_right ha (sq_pos_of_pos hS)]
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [hl,h]
  · rw [inv_mul_le_iff₀ (by positivity : 0 < 4 * D.Λ ^ 5)]
    apply le_of_mul_le_mul_left _ hd
    linarith only [mul_le_mul_of_nonneg_right he (abs_nonneg u),
      mul_le_mul_of_nonneg_left hu hq.le,mul_le_mul_of_nonneg_left hl (pow_nonneg hp.le 5)]

/-- Lemma 5.13 (nri:cap:sign, eq:cap-label-loss).
Apply Lemma 5.12 at an arbitrary direction of the full attained level. -/
theorem full_level (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hu : D.ratio y s ≤ 2 * D.b) {l : Point D.C.k → ℝ}
    (hl : ∀ z ∈ D.cap ∩ D.dirs y, ∂s * l z =
      D.rate y z - fderiv ℝ (fun x ↦ D.F (x, s)) y (D.L.Y (y, z)))
    (hz : z ∈ D.cap ∩ D.dirs y) (hf : D.L.f (y, z) = D.F (y, s)) :
    l z < -D.Γ y s (D.L.Y (y, z)) ∧
    (4 * D.Λ ^ 5)⁻¹ * |fderiv ℝ D.u y (D.L.Y (y, z))| ≤ -l z := by
  obtain ⟨S,hS,hw,he⟩ := discrepancy D hy hs z
  have hc := selected_cost D hy hs hz hf
  obtain ⟨_,hg,hd,h⟩ := square_original D y hy s hs z hz (D.V (y,s)) (D.P (y,s)) Jσ
    (selector D hy hs).1 (projection D hy hs hu) hc S hS.le he
  have hloss : ∂s * l z ≤ -S ^ 2 / 4 := by
    rw [hl z hz,base_rate D hy hs]
    exact h
  have hp := slope D hy hs
  have hΛ := zero_le_one.trans (D.C.bounds.1.trans (Square.constants D).2.1)
  have hm := hp.2.1.trans (mul_le_mul_of_nonneg_left hw hΛ)
  have hγ := ((Square.gamma_le D (y := y) (s := s) (v := D.L.Y (y,z))).mp le_rfl).1
  exact strict_loss D hS hp.1 hm hloss ((norm_nonneg _).trans hγ) hg hd

#print axioms strict_loss
#print axioms full_level

end DefinableGradient.Bands.Downward
