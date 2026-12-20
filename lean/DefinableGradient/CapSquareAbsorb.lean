module

public import DefinableGradient.CapSquareField

/-! # Absorption of the field errors and derivative maximum -/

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


/-- Lemma 5.12 (lem:cap-square, eq:cap-absorb).
Solve the two inequalities in the order of the proof. -/
theorem absorb {θ γ : ℝ} (hθ : 0 ≤ θ) (hS : 0 ≤ S)
    (h₁ : γ ≤ 2 * D.Λ ^ 5 * D.b * S + D.b * θ)
    (h₂ : θ ≤ 2 * D.Λ * (γ + D.b * S)) :
    θ ≤ D.Λ ^ 7 * D.b * S ∧ γ ≤ D.Λ ^ 6 * D.b * S := by
  have h := constants D
  have hb := h.2.2.2.2.2
  have hl := h.1
  have hΛ : 1 ≤ D.Λ := by linarith
  have hp := zero_le_one.trans hΛ
  have ha : (1 - 2 * D.Λ * D.b) * θ ≤ (4 * D.Λ ^ 6 + 2 * D.Λ) * D.b * S := by
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hp]
  have hc : (3:ℝ)/4 ≤ 1 - 2 * D.Λ * D.b := by
    linarith only [small_power D (i := 1) (by decide)]
  have hd : 4 * D.Λ ^ 6 + 2 * D.Λ ≤ 3/4 * D.Λ ^ 7 := by
    linarith only [le_self_pow₀ hΛ (by decide : (6:ℕ) ≠ 0),
      mul_le_mul_of_nonneg_right hl (pow_nonneg hp 6)]
  have he : θ ≤ D.Λ ^ 7 * D.b * S := by
    linarith only [(mul_le_mul_of_nonneg_right hc hθ).trans ha,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hb.le) hS]
  refine ⟨he,h₁.trans ?_⟩
  have hf : D.Λ ^ 2 * D.b ≤ 1 := (small_power D (by decide)).trans (by norm_num)
  have hg := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ D.Λ ^ 5 * D.b * S)
  have hh := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ D.Λ ^ 5 * D.b * S)
  linarith only [mul_le_mul_of_nonneg_left he hb.le,hg,hh,
    (by positivity : 0 ≤ D.Λ ^ 5 * D.b * S)]

/-- Lemma 5.12 (lem:cap-square, nri:cap:errors).
Substitute the angular estimate into the field inequality. -/
theorem errors (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hz : z ∈ D.cap ∩ D.dirs y) (hS : 0 ≤ S)
    (hY : ‖D.L.Y (y, z) + v‖ ≤ D.Λ * S + (‖D.L.ePar (y, z)‖ + ‖D.L.ePerp (y, z)‖))
    (hv : ‖toEuclideanLin (D.R y) v‖ ≤ D.Λ ^ 4 * D.b * S)
    (hp : ‖D.L.p (y, z)‖ ≤ D.L.a y * S) :
    ‖D.L.ePar (y, z)‖ + ‖D.L.ePerp (y, z)‖ ≤ D.Λ ^ 7 * D.b * S ∧
    D.L.a y * D.Γ y s (D.L.Y (y, z)) ≤ D.Λ ^ 6 * D.b * S := by
  have ha := (domain D hy).2.2.2
  have hc := constants D
  have hb := hc.2.2.2.2.2
  have hk := zero_le_one.trans D.constants.1
  apply absorb D (by positivity) hS (shifted D hy hs hS hY hv)
  have ht := ((gamma_le D (v := D.L.Y (y, z)) (y := y) (s := s)).mp le_rfl).1
  have hg := (norm_nonneg _).trans ht
  refine (field_errors D hy hs hz).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hc.2.2.1 (by norm_num))
    (add_le_add le_rfl ?_) (by positivity) (by have := hk.trans hc.2.2.1; positivity))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ ha).mpr hp) hb.le

#print axioms absorb
#print axioms errors

end DefinableGradient.Bands.Square
