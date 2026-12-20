module

public import DefinableGradient.HolderOriginalPartials
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), longitudinal and transverse estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {k : ℕ} {v : Point 3 → Point 2} {α R : ℝ}

/-- Proposition 9.4(v) (nri:holderexample), eq:power-longitudinal.
Apply the mean value theorem on a segment avoiding zero. If it contains
zero, add the two estimates from eq:power-scale on the two sides. -/
theorem power_longitudinal (hk : 2 ≤ k) (hv0 : v 0 = 0) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    (ha : α ∈ Ioo (0 : ℝ) 1) (hR : 1 ≤ R) {x s : ℝ} (hx : |x| ≤ R) (hs : |s| ≤ R)
    (y : Point 2) :
    let C := (2 * (k : ℝ) - 1) * R ^ (k - 2)
    ‖v (triple x y) - v (triple s y)‖ ≤ C * |x - s| ∧
      C * |x - s| ≤ C * (2 * R) ^ (1 - α) * |x - s| ^ α := by
  intro C
  have hR' : 0 < R := by linarith
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ 2 * (k : ℝ) - 1 := by linarith
  have hk0 : 0 ≤ 2 * (k : ℝ) - 1 := zero_le_one.trans hk1
  have hC : 0 ≤ C := mul_nonneg hk0 (by positivity)
  constructor
  · by_cases h0 : 0 ∈ uIcc x s
    · have hb (t : ℝ) (ht : |t| ≤ R) : ‖v (triple t y)‖ ≤ C * |t| := by
        apply ((power_bound hk hv0 hv).2 t y).trans
        rw [show k - 1 = k - 2 + 1 by omega,pow_succ]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact (pow_le_pow_left₀ (abs_nonneg _) ht _).trans
          (le_mul_of_one_le_left (by positivity) hk1)
      have he : |x - s| = |x| + |s| := by
        rcases mem_uIcc.mp h0 with ⟨h,h'⟩ | ⟨h,h'⟩
        · rw [abs_of_nonpos (sub_nonpos.mpr (h.trans h')),abs_of_nonpos h,abs_of_nonneg h']
          ring
        · rw [abs_of_nonneg (sub_nonneg.mpr (h.trans h')),abs_of_nonneg h',abs_of_nonpos h]
          ring
      rw [he,mul_add]
      exact (norm_sub_le _ _).trans (add_le_add (hb x hx) (hb s hs))
    have hw : uIcc x s ⊆ Icc (-R) R :=
      uIcc_subset_Icc (abs_le.mp hx) (abs_le.mp hs)
    let f := fun r ↦ v (triple r y)
    have hd (t) (ht : t ∈ uIcc x s) : DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ C := by
      have hne : t ≠ 0 := by rintro rfl; exact h0 ht
      obtain ⟨hder,hb⟩ := power_dx hk hv hne y
      refine ⟨hder.differentiableAt,?_⟩
      unfold f
      rw [hder.deriv,norm_smul,Real.norm_eq_abs,abs_pow,mul_comm]
      exact mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr (hw ht)) _)
        (by positivity) hk0
    rw [← Real.norm_eq_abs]
    exact (convex_uIcc x s).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hd t ht).1) (fun t ht ↦ (hd t ht).2) right_mem_uIcc left_mem_uIcc
  · have hd : |x - s| ≤ 2 * R := (abs_sub x s).trans ((add_le_add hx hs).trans_eq (two_mul R).symm)
    have he : |x - s| = |x - s| ^ (1 - α) * |x - s| ^ α := by
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith : 1 - α+α ≠ 0),sub_add_cancel,
        Real.rpow_one]
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC
    exact he.trans_le (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) hd (sub_nonneg.mpr ha.2.le)) (by positivity))

#print axioms power_longitudinal

/-- Proposition 9.4(v) (nri:holderexample), eq:power-transverse.
Interpolate the two upper bounds, allowing either one to vanish. -/
theorem shear_interpolate (ha : α ∈ Ioo (0 : ℝ) 1)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : min r s ≤ r ^ (1 - α) * s ^ α := by
  have h : 0 ≤ min r s := le_min hr hs
  calc
    min r s = (min r s) ^ (1 - α) * (min r s) ^ α := by
      rw [← Real.rpow_add' h (by linarith : 1 - α+α ≠ 0),sub_add_cancel,Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow h (min_le_left _ _) (sub_nonneg.mpr ha.2.le))
      (Real.rpow_le_rpow h (min_le_right _ _) ha.1.le) (by positivity) (by positivity)

#print axioms shear_interpolate

/-- Proposition 9.4(v) (nri:holderexample), eq:power-transverse.
Take the minimum of the size estimate and the mean value bound. In the
interpolated product the two powers of |x| cancel by the choice of α. -/
theorem power_transverse (hk : 2 ≤ k) (hv0 : v 0 = 0) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    (ha : α ∈ Ioo (0 : ℝ) 1) (hα : α = 1 - 1 / (k : ℝ))
    {x : ℝ} (hx : x ≠ 0) (y z : Point 2) :
    ‖v (triple x y) - v (triple x z)‖ ≤ 2 * min (|x| ^ (k - 1)) (|x|⁻¹ * ‖y - z‖) ∧
      2 * min (|x| ^ (k - 1)) (|x|⁻¹ * ‖y - z‖) ≤ 2 * ‖y - z‖ ^ α := by
  have hx' := abs_pos.mpr hx
  constructor
  · rw [mul_min_of_nonneg _ _ zero_le_two]
    apply le_min
    · rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add ((power_bound hk hv0 hv).2 x y)
        ((power_bound hk hv0 hv).2 x z))
    · rw [← mul_assoc]
      exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
        (fun t _ ↦ (power_dy hk hv hx t).1) (fun t _ ↦ (power_dy hk hv hx t).2)
        (mem_univ z) (mem_univ y)
  · apply mul_le_mul_of_nonneg_left _ zero_le_two
    apply (shear_interpolate ha (by positivity) (by positivity)).trans
    have he : (↑(k - 1) : ℝ) * (1 - α) = α := by
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,hα]
      field_simp
      ring
    rw [← Real.rpow_natCast_mul hx'.le,he,Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hx'.le,← mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos hx' α).ne',one_mul]

#print axioms power_transverse

end DefinableGradient.Examples
