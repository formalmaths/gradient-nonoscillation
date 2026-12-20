module

public import DefinableGradient.CapSpeedSize

/-! # Upper and lower bounds for the scaled speeds -/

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
Use the perpendicular error and the triangle inequality for the lower bound. -/
theorem lower (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) (hf : D.L.f (y, z) = D.F (y, s))
    (hu : D.ratio y s ≤ 2 * D.b) :
    (1 - 4 * D.Λ ^ 7 * D.b) * π₀ ≤ t₀ ^ 2 * ‖D.L.Z (y,z)‖ := by
  have ht := (Square.domain D hy).2.2.2
  have he : t₀ • D.L.Z (y,z) - D.L.ePerp (y,z) = -t₀⁻¹ • D.L.p (y,z) :=
    sub_eq_of_eq_add ((D.L.errors _ hz.2).2)
  have h := norm_sub_le (t₀ • D.L.Z (y,z)) (D.L.ePerp (y,z))
  rw [he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
    abs_of_pos (inv_pos.mpr ht),abs_of_pos ht,inv_mul_le_iff₀ ht] at h
  have hh := scaled_errors D hy hs hz hf hu
  linarith only [h,hh,mul_nonneg ht.le (norm_nonneg (D.L.ePar (y,z)))]

/-- Lemma 5.14 (nri:speed, eq:cap-speeds). Decompose the parallel
velocity into −v, −Δ and the parallel error before applying L. -/
theorem projected_velocity (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) :
    ‖L₀ Y₀‖ ≤ ‖L₀ v₀‖ + D.Λ * ‖δ₀‖ + D.Λ * ‖D.L.ePar (y,z)‖ := by
  have hm := (D.bounds y hy s hs 0).2.1
  have he : Y₀ = -D.vec y z + D.L.ePar (y,z) := (D.L.errors _ hz.2).1
  have h : Y₀ = -v₀ - δ₀ + D.L.ePar (y,z) := by rw [he]; abel
  rw [h,map_add,map_sub,map_neg]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_sub_le _ _).trans ?_) (Freezing.action hm _)
  rw [norm_neg]
  exact add_le_add le_rfl (Freezing.action hm _)

/-- Lemma 5.14 (nri:speed, eq:cap-speeds).
Insert the projection, displacement and scaled error bounds in order. -/
theorem upper (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) (hf : D.L.f (y, z) = D.F (y, s))
    (hu : D.ratio y s ≤ 2 * D.b) :
    t₀ ^ 2 * |fderiv ℝ D.u y Y₀| ≤ D.Λ * (2 * D.Λ ^ 4 + 3 * D.Λ ^ 2 + 4 * D.Λ ^ 8) * D.b * π₀ := by
  have ht := (Square.domain D hy).2.2.2
  have hb := (Square.constants D).2.2.2.2.2
  have hp := zero_le_one.trans (D.C.bounds.1.trans (Square.constants D).2.1)
  obtain ⟨_,hw,hg⟩ := angular D hy hs hz hf hu
  have h₁ := (Downward.projection D hy hs hu).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))
  have h₂ := (pair D hy hs hz hf hu).1.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have h₃ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (norm_nonneg (D.L.ePerp (y,z)))) ht.le).trans (scaled_errors D hy hs hz hf hu)
  have h₄ := mul_le_mul_of_nonneg_left (projected_velocity D hy hs hz) ht.le
  have hk : t₀ * ‖L₀ Y₀‖ ≤ (2 * D.Λ ^ 4 + 3 * D.Λ ^ 2 + 4 * D.Λ ^ 8) * D.b * π₀ := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hp,mul_le_mul_of_nonneg_left h₃ hp,h₄]
  have hu' := (D.bounds y hy s hs Y₀).2.2.1
  linarith only [mul_le_mul_of_nonneg_left hu' ht.le,mul_le_mul_of_nonneg_left hk hp]

#print axioms lower
#print axioms projected_velocity
#print axioms upper

end DefinableGradient.Bands.Speed
