module

public import DefinableGradient.HolderOriginalCircle
public import DefinableGradient.HolderOriginalLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.5 (prop:flat-shear), the flat spiral and its derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Flat
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {ρ : ℝ → ℝ} {v : Point 3 → Point 2}
variable {a : ℝ → ℝ} {c : ℝ → Point 2} {θ : ℝ → Point 3} {t : ℝ}

/-- Proposition 9.5 (prop:flat-shear, eq:flat-curve).
Substitution of a(t) in ρ and the unit-circle identity. -/
theorem curve_values (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2 * t) ^ (-(1 : ℝ) / 2) ∧
      c t = ρ (a t) • E (Real.log (a t)) ∧ θ t = triple (a t) (c t)) (ht : t ∈ Ioi (0 : ℝ)) :
    0 < a t ∧ (a t)^2 = (1 + 2*t)⁻¹ ∧ ρ (a t) = Real.exp (-t - 1/2) ∧
      ‖c t‖ = ρ (a t) ∧ Real.log (a t) = -(Real.log (1 + 2*t) / 2) := by
  obtain ⟨he, hc, _⟩ := hθ t ht
  have h : 0 < 1 + 2*t := by have := mem_Ioi.mp ht; positivity
  have ha : 0 < a t := by rw [he]; exact Real.rpow_pos_of_pos h _
  have hs : (a t)^2 = (1 + 2*t)⁻¹ := by
    rw [he, ← Real.rpow_mul_natCast h.le]
    norm_num
    exact Real.rpow_neg_one _
  have hr : ρ (a t) = Real.exp (-t - 1/2) := by
    rw [hρ _ ha.ne', hs, inv_inv]
    congr 1
    ring
  refine ⟨ha, hs, hr, ?_, ?_⟩
  · rw [hc, norm_smul, (shear_circle _).1, hr, Real.norm_of_nonneg (Real.exp_pos _).le, mul_one]
  · rw [he, Real.log_rpow h]
    ring

/-- Proposition 9.5 (prop:flat-shear, eq:flat-curve).
Differentiate the longitudinal coordinate by the chain rule. -/
theorem curve_a (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2 * t) ^ (-(1 : ℝ) / 2) ∧
      c t = ρ (a t) • E (Real.log (a t)) ∧ θ t = triple (a t) (c t)) (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt a (-(a t)^3) t := by
  have h : 0 < 1 + 2*t := by have := mem_Ioi.mp ht; positivity
  have hd := (((hasDerivAt_id' t).const_mul 2).const_add 1).rpow_const
    (p := -(1 : ℝ) / 2) (Or.inl h.ne')
  have he : a =ᶠ[𝓝 t] (fun r ↦ (1 + 2*r)^(-(1:ℝ)/2)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr using (hθ r hr).1
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  rw [Real.rpow_sub_one h.ne', ← (hθ t ht).1, pow_succ,
    (curve_values hρ hθ ht).2.1, div_eq_mul_inv (a t)]
  ring

/-- Proposition 9.5 (prop:flat-shear, eq:flat-curve).
At the transverse coordinate the denominator is twice ρ squared. -/
theorem curve_v (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2 * t) ^ (-(1 : ℝ) / 2) ∧
      c t = ρ (a t) • E (Real.log (a t)) ∧ θ t = triple (a t) (c t)) (ht : t ∈ Ioi (0 : ℝ)) :
    a t • v (θ t) = rot (c t) := by
  obtain ⟨ha, _, he, hn, _⟩ := curve_values hρ hθ ht
  have hr : 0 < ρ (a t) := he.symm ▸ Real.exp_pos _
  rw [(hθ t ht).2.2, hv _ _ ha.ne', hn, smul_smul]
  have h : a t * (2 * (a t)⁻¹ * (ρ (a t))^2 *
      ((ρ (a t))^2 + (ρ (a t))^2)⁻¹) = 1 := by field_simp; ring
  rw [h, one_smul]

/-- Proposition 9.5 (prop:flat-shear, eq:flat-curve).
The radial derivative is minus the radius, the angular speed is −a². -/
theorem curve_c (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2 * t) ^ (-(1 : ℝ) / 2) ∧
      c t = ρ (a t) • E (Real.log (a t)) ∧ θ t = triple (a t) (c t)) (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt c (-c t - (a t)^2 • rot (c t)) t := by
  obtain ⟨ha, _, he, _, _⟩ := curve_values hρ hθ ht
  have hl : HasDerivAt (fun r ↦ Real.log (a r)) (-(a t)^2) t := by
    apply ((curve_a hρ hθ ht).log ha.ne').congr_deriv
    field_simp
  have hc := (shear_circle (Real.log (a t))).2.scomp t hl
  have hr : HasDerivAt (fun r ↦ Real.exp (-r - 1/2)) (-ρ (a t)) t := by
    apply (((hasDerivAt_id' t).neg.sub_const (1/2)).exp).congr_deriv
    simp [he]
  have hd := hr.smul hc
  have hh : c =ᶠ[𝓝 t] (fun r ↦ Real.exp (-r - 1/2) • E (Real.log (a r))) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr'
    rw [(hθ r hr').2.1, (curve_values hρ hθ hr').2.2.1]
  apply (hd.congr_of_eventuallyEq hh).congr_deriv
  rw [(hθ t ht).2.1, he, map_smul, Function.comp_apply]
  module

/-- Proposition 9.5 (prop:flat-shear).
The longitudinal power and the exponential transverse radius both tend to zero. -/
theorem curve_limit (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2 * t) ^ (-(1 : ℝ) / 2) ∧
      c t = ρ (a t) • E (Real.log (a t)) ∧ θ t = triple (a t) (c t)) :
    Tendsto θ atTop (𝓝 0) := by
  apply triple_tendsto_zero (a := a) (c := c)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr using (hθ r hr).2.2
  · have h : Tendsto (fun t : ℝ ↦ 1 + 2*t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num))
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Function.comp_apply, (hθ r hr).1, neg_div]
  · have h := tendsto_atBot_add_const_right _ (-(1:ℝ)/2) tendsto_neg_atTop_atBot
    apply (Real.tendsto_exp_atBot.comp h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    obtain ⟨_, _, he, hn, _⟩ := curve_values hρ hθ hr
    rw [Function.comp_apply, hn, he, sub_eq_add_neg, neg_div]


#print axioms curve_values
#print axioms curve_a
#print axioms curve_v
#print axioms curve_c
#print axioms curve_limit

end DefinableGradient.Examples.Flat
