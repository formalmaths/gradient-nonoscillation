module

public import DefinableGradient.CapSignOriginal

/-! # The two scaled bounds for the momentum comparison -/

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

/-- Lemma 5.14 (nri:speed, eq:cap-projected-difference).
Use the selected projection from 5.13 in the pair bound at v. -/
theorem pair (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) (hf : D.L.f (y, z) = D.F (y, s))
    (hu : D.ratio y s ≤ 2 * D.b) :
    t₀ * ‖δ₀‖ ≤ D.Λ * D.b * γ₀ ∧
    t₀ ^ 2 * |⟪δ₀, g₀ v₀⟫| ≤ D.Λ ^ 5 * D.b * γ₀ * w₀ := by
  obtain ⟨hd,h⟩ := D.pair_bound y hy s hs z hz v₀ hf
  have ht := (Square.domain D hy).2.2.2
  have hp := zero_le_one.trans (D.C.bounds.1.trans (Square.constants D).2.1)
  have hm := Downward.projection D hy hs hu
  refine ⟨hd,?_⟩
  calc
    _ = t₀ * (t₀ * |⟪δ₀, g₀ v₀⟫|) := by ring
    _ ≤ t₀ * (D.Λ * γ₀ * ‖L₀ v₀‖) := mul_le_mul_of_nonneg_left h ht.le
    _ = D.Λ * γ₀ * (t₀ * ‖L₀ v₀‖) := by ring
    _ ≤ D.Λ * γ₀ * (D.Λ ^ 4 * D.b * w₀) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

/-- Lemma 5.14 (nri:speed, eq:cap-momentum).
Bound the scaled quadratic term by the metric norm times the
squared displacement bound. -/
theorem quadratic (hy : y ∈ D.B)
    (hd : t₀ * ‖δ₀‖ ≤ D.Λ * D.b * γ₀) :
    t₀ ^ 2 * ⟪δ₀, g₀ δ₀⟫ ≤ D.Λ ^ 3 * D.b ^ 2 * γ₀ ^ 2 := by
  obtain ⟨_,hu,_,ht⟩ := Square.domain D hy
  have hh := (Square.constants D).2.1
  have hp := zero_le_one.trans (D.C.bounds.1.trans hh)
  have hm := ((le_max_left _ _).trans ((Comparison.metric_bounds D.C D.L).2 y hu)).trans hh
  have he : ⟪δ₀, g₀ δ₀⟫ ≤ ‖δ₀‖ * (D.Λ * ‖δ₀‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (Freezing.action hm _) (norm_nonneg _))
  calc
    _ ≤ t₀ ^ 2 * (‖δ₀‖ * (D.Λ * ‖δ₀‖)) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = D.Λ * (t₀ * ‖δ₀‖) ^ 2 := by ring
    _ ≤ D.Λ * (D.Λ * D.b * γ₀) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) hp
    _ = _ := by ring

#print axioms pair
#print axioms quadratic

end DefinableGradient.Bands.Speed
