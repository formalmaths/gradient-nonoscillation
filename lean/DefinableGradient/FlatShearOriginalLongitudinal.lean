module

public import DefinableGradient.FlatShearOriginalPartials
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.5 (prop:flat-shear), the longitudinal modulus -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Flat
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {ρ : ℝ → ℝ} {v : Point 3 → Point 2} {x α : ℝ}
local notation "K₀" => (2 * (4 / Real.exp 1)^2 + 2 / Real.exp 1)

/-- Proposition 9.5 (prop:flat-shear, eq:flat-partials).
Bound the two contributions with q = 4 and q = 2. -/
theorem uniform_dx (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (hx : x ≠ 0) (y : Point 2) :
    ‖deriv (fun s ↦ v (triple s y)) x‖ ≤ K₀ := by
  have h₄ := decay hρ hx (by norm_num : (0 : ℝ) < 4)
  have h₂ := decay hρ hx (by norm_num : (0 : ℝ) < 2)
  rw [show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two, Real.rpow_ofNat,
    show |x| ^ 4 = x ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at h₄
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, Real.rpow_two, sq_abs] at h₂
  apply (partial_x hρ hv hx y).2.trans
  rw [add_mul, mul_assoc, ← div_eq_inv_mul, ← div_eq_inv_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity : 0 < x ^ 4)).mpr h₄) zero_le_two)
    ((div_le_iff₀ (by positivity : 0 < x ^ 2)).mpr h₂)

/-- Proposition 9.5 (prop:flat-shear, eq:flat-longitudinal).
Use the mean value theorem on each side of zero. The ratio bound gives
continuity at zero, so the two estimates extend to the endpoints. -/
theorem longitudinal_lip (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv0 : ∀ y, v (triple 0 y) = 0)
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (x s : ℝ) (y : Point 2) :
    ‖v (triple x y) - v (triple s y)‖ ≤ K₀ * |x - s| := by
  let f := fun u ↦ v (triple u y)
  have hseg (S : Set ℝ) (hc : Convex ℝ S) (hz : ∀ u ∈ S, u ≠ 0)
      {u r : ℝ} (hu : u ∈ S) (hr : r ∈ S) : ‖f u - f r‖ ≤ K₀ * |u - r| := by
    rw [← Real.norm_eq_abs]
    exact hc.norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (partial_x hρ hv (hz t ht) y).1)
      (fun t ht ↦ uniform_dx hρ hv (hz t ht) y) hr hu
  by_cases hz : 0 ∈ uIcc x s
  · have ht : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ (ratio_zero hρ)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (scale hρ hv hr y).2
    have hlim (S : Set ℝ) (hc : Convex ℝ S) (hS : ∀ u ∈ S, u ≠ 0)
        [NeBot (𝓝[S] 0)] {u : ℝ} (hu : u ∈ S) : ‖f u‖ ≤ K₀ * |u| := by
      have ht' := ht.mono_left (nhdsWithin_mono 0 (show S ⊆ {0}ᶜ from fun t h ↦ hS t h))
      have hl := (tendsto_const_nhds (x := f u) |>.sub ht').norm
      have hr := ((tendsto_const_nhds (x := u)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := S) (a := (0 : ℝ))))).abs.const_mul K₀
      have h := le_of_tendsto_of_tendsto hl hr
        (eventually_of_mem self_mem_nhdsWithin (fun _ h ↦ hseg S hc hS hu h))
      simpa using h
    have hb (u : ℝ) : ‖f u‖ ≤ K₀ * |u| := by
      rcases lt_trichotomy u 0 with h | h | h
      · exact hlim (Iio 0) (convex_Iio _) (fun _ hu ↦ ne_of_lt hu) h
      · simp [f, h, hv0]
      · exact hlim (Ioi 0) (convex_Ioi _) (fun _ hu ↦ ne_of_gt hu) h
    have he : |x - s| = |x| + |s| := by
      rcases mem_uIcc.mp hz with ⟨h,h'⟩ | ⟨h,h'⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr (h.trans h')), abs_of_nonpos h, abs_of_nonneg h']
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (h.trans h')), abs_of_nonneg h', abs_of_nonpos h]
        ring
    rw [he, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (hb x) (hb s))
  · exact hseg (uIcc x s) (convex_uIcc _ _) (fun _ h he ↦ hz (he ▸ h))
      left_mem_uIcc right_mem_uIcc

/-- Proposition 9.5 (prop:flat-shear, eq:flat-longitudinal).
Combine the Lipschitz estimate and the bound 2 by separating distances
at one. -/
theorem longitudinal (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv0 : ∀ y, v (triple 0 y) = 0)
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (ha : α ∈ Ioo (0 : ℝ) 1) (x s : ℝ) (y : Point 2) :
    ‖v (triple x y) - v (triple s y)‖ ≤ min (K₀ * |x - s|) 2 ∧
      min (K₀ * |x - s|) 2 ≤ (K₀ + 2) * |x - s| ^ α := by
  refine ⟨le_min (longitudinal_lip hρ hv0 hv _ _ _) ?_, ?_⟩
  · apply (norm_sub_le _ _).trans
    linarith [unit_bound hρ hv0 hv (triple x y), unit_bound hρ hv0 hv (triple s y)]
  rcases le_total |x - s| 1 with h | h
  · apply (min_le_left _ _).trans
    have he : |x - s| ≤ |x - s| ^ α := by
      rcases (abs_nonneg (x - s)).eq_or_lt with h₀ | h₀
      · rw [← h₀]; positivity
      simpa using Real.rpow_le_rpow_of_exponent_ge h₀ h ha.2.le
    exact mul_le_mul (le_add_of_nonneg_right zero_le_two) he (abs_nonneg _) (by positivity)
  · apply (min_le_right _ _).trans
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ K₀)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h ha.1.le))

#print axioms uniform_dx
#print axioms longitudinal_lip
#print axioms longitudinal

end DefinableGradient.Examples.Flat
