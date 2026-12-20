module

public import DefinableGradient.EscapeOriginalOrbit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Crossings at odd half turns -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

variable {k l : ℕ} {A : Mat 2} {s : ℝ → ℝ} {d : Point 3 → ℝ} {v : Point 3 → Point 2}
    {M : Point 3 → Mat 3}
variable {c : ℝ → Point 2} {θ : ℝ → Point 3} {F G : Point 3 → ℝ}

/-- Proposition 9.6 (prop:metric), it:crossings. Choose a large j
and impose t² = exp((2j + 1)π)−1. The product rule gives the signed
nonzero derivative of the first transverse coordinate. -/
theorem crossings (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (hk : 0 < k) (ht : ∀ t ∈ Ioi (1 : ℝ),
      c t = (s t ^ k)⁻¹ • E (Real.log (s t)) ∧ θ t = triple t (c t))
    {T : ℝ} (hT : T ∈ Ioi (1 : ℝ)) :
    ∃ j : ℕ, ∃ t > T, t ^ 2 = Real.exp ((2 * j + 1) * Real.pi) - 1 ∧
      c t 0 = 0 ∧ deriv (fun r ↦ c r 0) t = (-1 : ℝ) ^ (j + 1) * t * (s t ^ (k + 2))⁻¹ ∧
      deriv (fun r ↦ c r 0) t ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_nat_gt (Real.log (1+T ^ 2) / Real.pi)
  have hm : 1 + T ^ 2 < Real.exp ((2 * j + 1) * Real.pi) := by
    apply (Real.log_lt_iff_lt_exp (by positivity)).mp
    have h := (div_lt_iff₀ Real.pi_pos).mp hj
    exact h.trans (mul_lt_mul_of_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) j])
      Real.pi_pos)
  let t := Real.sqrt (Real.exp ((2 * j + 1) * Real.pi) - 1)
  have he : t ^ 2 = Real.exp ((2 * j + 1) * Real.pi) - 1 :=
    Real.sq_sqrt (by nlinarith)
  have hT' := zero_lt_one.trans hT
  have hlt : T < t := by
    rw [← sq_lt_sq₀ hT'.le (Real.sqrt_nonneg _),he]
    linarith
  have hI : t ∈ Ioi (1 : ℝ) := lt_trans hT hlt
  have hp := hT'.trans hlt
  obtain ⟨he',h1,_,_⟩ := root_scale hs t
  have hs' := zero_lt_one.trans_le h1
  have hlog : Real.log (s t) = (j : ℝ) * Real.pi + Real.pi/2 := by
    have hh := congrArg Real.log (he'.trans (show 1 + t ^ 2 = Real.exp ((2 * j + 1) * Real.pi)
      by rw [he]; ring))
    rw [Real.log_pow,Real.log_exp,Nat.cast_ofNat] at hh
    linarith
  have hcos : Real.cos (Real.log (s t)) = 0 := by
    rw [hlog,Real.cos_add_pi_div_two,Real.sin_nat_mul_pi,neg_zero]
  have hsin : Real.sin (Real.log (s t)) = (-1 : ℝ) ^ j := by
    rw [hlog,Real.sin_add_pi_div_two,Real.cos_nat_mul_pi]
  have hcoord (r) (hr : r ∈ Ioi (1 : ℝ)) :
      c r 0 = (s r ^ k)⁻¹ * Real.cos (Real.log (s r)) := by
    rw [(ht r hr).1]
    rfl
  have hd := (inverse_power_deriv hs hk t).mul (angular hs t).cos
  have hd' : deriv (fun r ↦ c r 0) t = (-1 : ℝ) ^ (j + 1) * t * (s t ^ (k + 2))⁻¹ := by
    rw [(hd.congr_of_eventuallyEq (f₁ := fun r ↦ c r 0)
      (by filter_upwards [isOpen_Ioi.mem_nhds hI] with r hr using hcoord r hr)).deriv,
      hcos,hsin,← he',pow_succ]
    rw [pow_add]
    ring
  exact ⟨j,t,hlt,he,by rw [hcoord _ hI,hcos,mul_zero],hd',by
    rw [hd']
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hp.ne')
      (inv_ne_zero (pow_ne_zero _ hs'.ne'))⟩

#print axioms crossings

end DefinableGradient.Examples.Escape
