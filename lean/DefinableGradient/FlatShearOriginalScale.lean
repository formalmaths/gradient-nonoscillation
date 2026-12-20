module

public import DefinableGradient.HolderOriginalComponents
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.5 (prop:flat-shear), profile and Gaussian scale estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Flat
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {ρ : ℝ → ℝ} {v : Point 3 → Point 2} {x α : ℝ}

/-- Proposition 9.5 (prop:flat-shear).
The two Gaussian maxima used in the proof are the cases r = 1 and q = 1.
The maximum occurs at s = √(q/r). -/
theorem gaussian {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    IsGreatest ((fun s : ℝ ↦ s ^ q * Real.exp (-(r * s ^ 2) / 2)) '' Ioi 0)
      ((q / (Real.exp 1 * r)) ^ (q / 2)) := by
  have he := Real.exp_pos 1
  have hs := Real.sqrt_pos.mpr (div_pos hq hr)
  have hqr := div_pos hq (mul_pos he hr)
  have hlog := Real.log_div hq.ne' (mul_pos he hr).ne'
  rw [Real.log_mul he.ne' hr.ne', Real.log_exp] at hlog
  constructor
  · refine ⟨Real.sqrt (q / r), hs, ?_⟩
    apply Real.log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity)
    rw [Real.log_mul (Real.rpow_pos_of_pos hs q).ne' (Real.exp_pos _).ne',
      Real.log_rpow hs, Real.log_sqrt (by positivity), Real.log_div hq.ne' hr.ne',
      Real.log_exp, Real.sq_sqrt (by positivity), Real.log_rpow hqr, hlog,
      mul_div_cancel₀ _ hr.ne']
    ring
  · rintro _ ⟨s, hs', rfl⟩
    have hs : 0 < s := hs'
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    rw [Real.log_mul (Real.rpow_pos_of_pos hs q).ne' (Real.exp_pos _).ne',
      Real.log_rpow hs, Real.log_exp, Real.log_rpow hqr, hlog]
    have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hr (pow_pos hs 2)) hq)
    rw [Real.log_div (by positivity) hq.ne', Real.log_mul hr.ne' (by positivity),
      Real.log_pow, Nat.cast_ofNat] at h
    have h' := mul_le_mul_of_nonneg_left h hq.le
    rw [mul_sub q _ 1, mul_div_cancel₀ _ hq.ne'] at h'
    linarith

/-- Proposition 9.5 (prop:flat-shear, eq:flat-scale).
Factor out x⁻¹ρ(x) and apply the unit bound on H in Lemma 9.3. -/
theorem scale (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (hx : x ≠ 0) (y : Point 2) :
    v (triple x y) = (x⁻¹ * ρ x) • H ((ρ x)⁻¹ • y) ∧
      ‖v (triple x y)‖ ≤ |x|⁻¹ * ρ x := by
  have hr : 0 < ρ x := by rw [hρ _ hx]; exact Real.exp_pos _
  have he : v (triple x y) = (x⁻¹ * ρ x) • H ((ρ x)⁻¹ • y) := by
    rw [hv _ _ hx, H, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, map_smul,
      smul_smul, smul_smul]
    change _ = _ • rot y
    congr 1
    rw [inv_pow, ← div_eq_inv_mul (‖y‖ ^ 2) (ρ x ^ 2),
      one_add_div (by positivity : (ρ x)^2 ≠ 0)]
    field_simp
  refine ⟨he, ?_⟩
  rw [he, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hr]
  exact mul_le_of_le_one_right (by positivity) (profile_bounds_original _).1

/-- Proposition 9.5 (prop:flat-shear, before eq:flat-order).
Apply the Gaussian maximum to s = |x|⁻¹, with the exact constant. -/
theorem decay (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hx : x ≠ 0) {q : ℝ} (hq : 0 < q) :
    ρ x ≤ (q / Real.exp 1) ^ (q / 2) * |x| ^ q := by
  have hp := abs_pos.mpr hx
  have h := (gaussian hq one_pos).2
    (mem_image_of_mem _ (show |x|⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.mpr hp))
  rw [one_mul, mul_one, inv_pow, sq_abs, Real.inv_rpow hp.le, ← hρ _ hx,
    ← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos hp _)] at h
  exact h

/-- Proposition 9.5 (prop:flat-shear, after eq:flat-partials).
The q = 2 estimate controls the factor on approaching x = 0. -/
theorem ratio_zero (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2)) :
    Tendsto (fun x ↦ |x|⁻¹ * ρ x) (𝓝[≠] 0) (𝓝 0) := by
  have hu : Tendsto (fun x : ℝ ↦ (2 / Real.exp 1) * |x|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).abs.const_mul (2 / Real.exp 1) :
      Tendsto _ (𝓝[≠] (0 : ℝ)) _)
  apply squeeze_zero' _ _ hu
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hρ x hx]
    positivity
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    have h := decay hρ hx' (by norm_num : (0 : ℝ) < 2)
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, Real.rpow_two] at h
    rw [← div_eq_inv_mul, div_le_iff₀ (abs_pos.mpr hx'), mul_assoc, ← sq]
    exact h

#print axioms gaussian
#print axioms scale
#print axioms decay
#print axioms ratio_zero

end DefinableGradient.Examples.Flat
