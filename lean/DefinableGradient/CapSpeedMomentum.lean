module

public import DefinableGradient.CapSpeedPair

/-! # The momentum inequality from minimality on the attained level -/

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

/-- Lemma 5.14 (nri:speed, eq:cap-momentum).
Expand the cost inequality with the symmetric metric and clear t⁻². -/
theorem expand_cost (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) (hf : D.L.f (y, z) = D.F (y, s)) :
    (w₀ - π₀) * γ₀ ≤ 2 * t₀ ^ 2 * ⟪δ₀, g₀ v₀⟫ + t₀ ^ 2 * ⟪δ₀, g₀ δ₀⟫ := by
  obtain ⟨_,hy',_,ht⟩ := Square.domain D hy
  have h := mul_le_mul_of_nonneg_left (Downward.selected_cost D hy hs hz hf)
    (sq_nonneg t₀)
  have ht' := ((Comparison.metric_bounds D.C D.L).1 _ hy').1
  have hg := DiskMetric.pair_transpose (D.L.gbar y) (D.vec y z) v₀
  rw [← ht',real_inner_comm v₀ _] at hg
  have h₀ : t₀ ^ 2 * (t₀ ^ (-2 : ℤ)) = 1 := by
    rw [_root_.zpow_neg,zpow_ofNat,mul_inv_cancel₀ (by positivity)]
  simp only [CapData.mass,CapData.cost,mul_add,← mul_assoc,h₀,one_mul] at h
  rw [map_sub,inner_sub_right,inner_sub_left,inner_sub_left,hg]
  linarith only [h]

/-- Lemma 5.14 (nri:speed, eq:cap-momentum).
Combine the two scaled bounds, using |w| ≤ γ, b ≤ 1 and Λ ≥ 8. -/
theorem momentum (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) (hf : D.L.f (y, z) = D.F (y, s))
    (hu : D.ratio y s ≤ 2 * D.b) :
    (w₀ - π₀) * γ₀ ≤ D.Λ ^ 6 * D.b * γ₀ ^ 2 := by
  have hc := Square.constants D
  have hb := hc.2.2.2.2.2
  have hl := D.C.bounds.1.trans hc.2.1
  have hp := zero_le_one.trans hl
  have hb' : D.b ≤ 1 := by
    simpa using (Square.small_power D (i := 0) (by decide)).trans (show (1:ℝ)/8 ≤ 1 by norm_num)
  obtain ⟨hd,he⟩ := pair D hy hs hz hf hu
  have hu' := (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans he
  have hw : w₀ ≤ γ₀ := le_add_of_nonneg_left (norm_nonneg _)
  have h₀ : D.Λ ^ 3 * D.b ≤ D.Λ ^ 5 :=
    (mul_le_of_le_one_right (by positivity) hb').trans
      (pow_le_pow_right₀ hl (by decide : 3 ≤ (5:ℕ)))
  have hk : 2 * D.Λ ^ 5 * D.b + D.Λ ^ 3 * D.b ^ 2 ≤ D.Λ ^ 6 * D.b := by
    have h : 3 * D.Λ ^ 5 ≤ D.Λ ^ 6 := by
      linarith only [mul_le_mul_of_nonneg_right hc.1 (pow_nonneg hp 5),pow_nonneg hp 5]
    linarith only [mul_le_mul_of_nonneg_right h hb.le,mul_le_mul_of_nonneg_right h₀ hb.le]
  calc
    _ ≤ _ := expand_cost D hy hs hz hf
    _ ≤ (2 * D.Λ ^ 5 * D.b + D.Λ ^ 3 * D.b ^ 2) * γ₀ ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ D.Λ ^ 5 * D.b * γ₀)
      linarith only [hu',ha,quadratic D hy hd]
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (sq_nonneg _)

#print axioms expand_cost
#print axioms momentum

end DefinableGradient.Bands.Speed
