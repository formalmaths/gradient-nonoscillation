module

public import DefinableGradient.FlatShearOriginalCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.5 (prop:flat-shear), the exact times and slopes of the crossings -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Flat
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {ρ : ℝ → ℝ} {v : Point 3 → Point 2}
variable {a : ℝ → ℝ} {c : ℝ → Point 2} {θ : ℝ → Point 3} {t : ℝ}

/-- Proposition 9.5 (prop:flat-shear, part (viii)).
The first transverse coordinate is the product of the exponential and cosine. -/
theorem first_coordinate (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2 * t) ^ (-(1 : ℝ) / 2) ∧
      c t = ρ (a t) • E (Real.log (a t)) ∧ θ t = triple (a t) (c t)) (ht : t ∈ Ioi (0 : ℝ)) :
    c t 0 = Real.exp (-t - 1/2) * Real.cos (Real.log (1 + 2*t) / 2) := by
  obtain ⟨_, _, hr, _, hl⟩ := curve_values hρ hθ ht
  rw [(hθ t ht).2.1, hr, hl]
  change _ * Real.cos _ = _
  rw [Real.cos_neg]

/-- Proposition 9.5 (prop:flat-shear, part (viii)).
At each indicated time evaluate the zero and its derivative by the product and chain rules. -/
theorem crossing_slope (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2 * t) ^ (-(1 : ℝ) / 2) ∧
      c t = ρ (a t) • E (Real.log (a t)) ∧ θ t = triple (a t) (c t)) (ht : t ∈ Ioi (0 : ℝ)) (j : ℕ)
    (he : 2 * t = Real.exp ((2 * j + 1) * Real.pi) - 1) :
    c t 0 = 0 ∧ deriv (fun r ↦ c r 0) t = (-1 : ℝ)^(j+1) * (a t)^2 * Real.exp (-t - 1/2) ∧
      deriv (fun r ↦ c r 0) t ≠ 0 := by
  have hs : Real.log (1 + 2*t) / 2 = Real.pi / 2 + j * Real.pi := by
    rw [he, add_sub_cancel, Real.log_exp]
    ring
  have hcos : Real.cos (Real.log (1 + 2*t) / 2) = 0 := by
    rw [hs, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
  have hsin : Real.sin (Real.log (1 + 2*t) / 2) = (-1 : ℝ)^j := by
    rw [hs, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  refine ⟨by rw [first_coordinate hρ hθ ht, hcos, mul_zero], ?_⟩
  have h : 0 < 1 + 2*t := by have := mem_Ioi.mp ht; positivity
  have h₁ := ((hasDerivAt_id' t).neg.sub_const (1/2)).exp
  have h₂ := (((((hasDerivAt_id' t).const_mul 2).const_add 1).log h.ne').div_const 2).cos
  have hd := h₁.mul h₂
  have hh : (fun r ↦ c r 0) =ᶠ[𝓝 t]
      (fun r ↦ Real.exp (-r - 1/2) * Real.cos (Real.log (1 + 2*r) / 2)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr using first_coordinate hρ hθ hr
  obtain ⟨ha, hs', _⟩ := curve_values hρ hθ ht
  have hd' : deriv (fun r ↦ c r 0) t = (-1 : ℝ)^(j+1) * (a t)^2 * Real.exp (-t - 1/2) := by
    rw [(hd.congr_of_eventuallyEq hh).deriv, hcos, hsin, hs', pow_succ]
    simp only [Pi.neg_apply]
    ring
  refine ⟨hd', ?_⟩
  rw [hd']
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ha.ne'))
    (Real.exp_pos _).ne'

/-- Proposition 9.5 (prop:flat-shear, part (viii)).
Unboundedness of the exponential sequence gives an arbitrarily late transverse crossing. -/
theorem crossings (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = (1 + 2 * t) ^ (-(1 : ℝ) / 2) ∧
      c t = ρ (a t) • E (Real.log (a t)) ∧ θ t = triple (a t) (c t)) {T : ℝ}
    (hT : T ∈ Ioi (0 : ℝ)) :
    ∃ t > T, c t 0 = 0 ∧ deriv (fun r ↦ c r 0) t ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (1 + 2*T) / Real.pi)
  let j := n + 1
  have h₁ : 1 + 2*T < Real.exp ((2 * j + 1) * Real.pi) := by
    have hp := mem_Ioi.mp hT
    apply (Real.log_lt_iff_lt_exp (by positivity : 0 < 1 + 2*T)).mp
    refine (div_lt_iff₀ Real.pi_pos).mp hn |>.trans ?_
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    dsimp [j]
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  let s := (Real.exp ((2 * j + 1) * Real.pi) - 1) / 2
  have hs : T < s := by unfold s; linarith
  have he : 2*s = Real.exp ((2 * j + 1) * Real.pi) - 1 := by unfold s; ring
  obtain ⟨hz, _, hd⟩ := crossing_slope hρ hθ (mem_Ioi.mpr ((mem_Ioi.mp hT).trans hs)) j he
  exact ⟨s, hs, hz, hd⟩


#print axioms first_coordinate
#print axioms crossing_slope
#print axioms crossings

end DefinableGradient.Examples.Flat
