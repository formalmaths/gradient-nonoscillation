module

public import DefinableGradient.HolderOriginalLimit
public import DefinableGradient.HolderOriginalUnit
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), convergence, spherical variation and crossings -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

open Time
variable {k : ℕ} {a : ℝ → ℝ} {c : ℝ → Point 2} {θ : ℝ → Point 3}
    (hθ : ∀ t ∈ Ioi (0 : ℝ), a t = Real.exp (-t) ∧
      c t = Real.exp (-(k : ℝ) * t) • E (-t) ∧ θ t = triple (a t) (c t))
include hθ

/-- Proposition 9.4(viii) (nri:holderexample).
Both amplitudes decay exponentially on the positive time interval. -/
theorem power_limit (hk : 2 ≤ k) : Tendsto θ atTop (𝓝 0) := by
  have h0 : ∀ᶠ t in atTop, t ∈ Ioi (0 : ℝ) := eventually_gt_atTop _
  have hp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  apply triple_tendsto_zero (a := a) (c := c)
  · exact h0.mono fun t ht ↦ (hθ t ht).2.2
  · exact Real.tendsto_exp_neg_atTop_nhds_zero.congr' (h0.mono fun t ht ↦ (hθ t ht).1.symm)
  · have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp))
    apply h.congr'
    filter_upwards [h0] with t ht
    rw [(hθ t ht).2.1]
    exact (power_spiral k t).1.symm

#print axioms power_limit

/-- Proposition 9.4(ix) (nri:holderexample), eq:power-sphere.
Divide the curve by its first coordinate. The remaining planar vector
rotates at speed one with amplitude exp(−(k−1)t). -/
theorem power_sphere (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    let u := fun r ↦ Real.exp (-((k : ℝ) - 1) * r) • E (-r)
    u t = (a t)⁻¹ • c t ∧ unitMap (θ t) = unitMap (triple 1 (u t)) ∧
    ‖deriv (unitMap ∘ θ) t‖ ≤ ‖deriv u t‖ ∧
    ‖deriv u t‖ ≤ (k : ℝ) * Real.exp (-((k : ℝ) - 1) * t) := by
  intro u
  have he (r) (hr : r ∈ Ioi (0 : ℝ)) : u r = (a r)⁻¹ • c r := by
    rw [(hθ r hr).1,(hθ r hr).2.1,← Real.exp_neg,smul_smul,← Real.exp_add]
    unfold u
    rw [show -((k : ℝ)-1)*r = - -r + -(k : ℝ)*r by ring]
  have htr : ∀ᶠ r in 𝓝 t, ∃ b > (0 : ℝ), θ r = b • triple 1 (u r) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
    have hp : 0 < a r := by rw [(hθ r hr).1]; exact Real.exp_pos _
    refine ⟨a r,hp,?_⟩
    have hv : a r • u r = c r := by rw [he r hr,smul_inv_smul₀ hp.ne']
    rw [(hθ r hr).2.2,← hv]
    ext i
    fin_cases i <;> simp [triple]
  obtain ⟨hn,hd⟩ := power_spiral ((k : ℝ)-1) t
  have hdu : deriv u t = (-((k : ℝ)-1)) • u t - rot (u t) := hd.deriv
  obtain ⟨h₁,h₂⟩ := shear_sphere_deriv htr (u := u) hd
  refine ⟨he t ht,h₁,hdu.symm ▸ h₂,?_⟩
  rw [hdu]
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  apply (norm_sub_le _ _).trans
  have hj : ‖rot (u t)‖ = ‖u t‖ := norm_rotation _
  change ‖u t‖ = _ at hn
  rw [hj,norm_smul,norm_neg,Real.norm_of_nonneg (by linarith : 0 ≤ (k : ℝ) - 1),hn]
  exact le_of_eq (by ring)

#print axioms power_sphere

omit hθ in
/-- Proposition 9.4(ix) (nri:holderexample). Evaluate
the improper integral of the exponential majorant. -/
theorem power_majorant (hk : 2 ≤ k) :
    let g := fun t ↦ (k : ℝ) * Real.exp (-((k : ℝ) - 1) * t)
    IntegrableOn g (Ioi (0 : ℝ)) ∧
      ∫ t in Ioi (0 : ℝ), g t = (k : ℝ) * ((k : ℝ) - 1)⁻¹ := by
  intro g
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have h : -((k : ℝ)-1) < 0 := by linarith
  refine ⟨(integrableOn_exp_mul_Ioi h 0).const_mul (k : ℝ),?_⟩
  unfold g
  rw [integral_const_mul,integral_exp_mul_Ioi h,mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]

#print axioms power_majorant

/-- Proposition 9.4(ix) (nri:holderexample).
Use the exponential majorant for the spherical speed. -/
theorem power_length (hk : 2 ≤ k) :
    IntegrableOn (fun t ↦ ‖deriv (unitMap ∘ θ) t‖) (Ioi (0 : ℝ)) := by
  apply (power_majorant hk).1.mono' (aestronglyMeasurable_deriv _ _).norm
  filter_upwards [ae_restrict_mem (isOpen_Ioi.measurableSet)] with t ht
  obtain ⟨_,_,h₁,h₂⟩ := power_sphere hθ hk ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact h₁.trans h₂

#print axioms power_length

/-- Proposition 9.4(x) (nri:holderexample). At
the half-odd multiples of π the first component vanishes and the
product rule gives its signed, nonzero derivative. -/
theorem power_crossings {T : ℝ} (hT : T ∈ Ioi (0 : ℝ)) :
    ∃ t > T, c t 0 = 0 ∧ deriv (fun r ↦ c r 0) t ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_nat_gt (T / Real.pi)
  let t := (j : ℝ) * Real.pi + Real.pi / 2
  have ht : T < t := ((div_lt_iff₀ Real.pi_pos).mp hj).trans
    (lt_add_of_pos_right _ (half_pos Real.pi_pos))
  have ht' : t ∈ Ioi (0 : ℝ) := lt_trans hT ht
  have he (r) (hr : r ∈ Ioi (0 : ℝ)) :
      c r 0 = Real.exp (-(k : ℝ) * r) * Real.cos r := by
    rw [(hθ r hr).2.1]
    exact congrArg (fun z ↦ Real.exp (-(k : ℝ) * r) * z) (Real.cos_neg r)
  have hcos : Real.cos t = 0 := by
    unfold t
    rw [Real.cos_add_pi_div_two, Real.sin_nat_mul_pi,neg_zero]
  have hsin : Real.sin t = (-1 : ℝ)^j := by
    unfold t
    rw [Real.sin_add_pi_div_two,Real.cos_nat_mul_pi]
  have hd := ((((hasDerivAt_id' t).const_mul (-(k : ℝ))).exp).mul (Real.hasDerivAt_cos t))
  have hd' : deriv (fun r ↦ c r 0) t = (-1 : ℝ)^(j+1) * Real.exp (-(k : ℝ)*t) := by
    rw [(hd.congr_of_eventuallyEq (f₁ := fun r ↦ c r 0)
      (by filter_upwards [isOpen_Ioi.mem_nhds ht'] with r hr using he r hr)).deriv,
      hcos,hsin,pow_succ]
    ring
  refine ⟨t,ht,by rw [he t ht',hcos,mul_zero],?_⟩
  rw [hd']
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.exp_pos _).ne'

#print axioms power_crossings

end DefinableGradient.Examples
