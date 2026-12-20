module

public import DefinableGradient.EscapeOriginalOrbit
public import DefinableGradient.HolderOriginalUnit
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Spherical speed and its integrable power bound -/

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

open Time

/-- Proposition 9.6 (prop:metric), eq:escape-sphere. Normalize after
dividing the curve by t, and differentiate the rescaled planar part. -/
theorem sphere (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2))
    (ha : A = J - (k : ℝ) • (1 : Mat 2)) (ht : ∀ t ∈ Ioi (1 : ℝ),
      c t = (s t ^ k)⁻¹ • E (Real.log (s t)) ∧ θ t = triple t (c t))
    {t : ℝ} (ht' : t ∈ Ioi (1 : ℝ)) (hn : ‖c t‖ = (s t ^ k)⁻¹)
    (hd : HasDerivAt c ((t * (1 + t ^ 2)⁻¹) • act A (c t)) t) :
    let f := fun u ↦ u⁻¹ • c u
    unitMap (θ t) = unitMap (triple 1 (f t)) ∧
    ‖deriv (unitMap ∘ θ) t‖ ≤ ‖deriv f t‖ ∧
    ‖deriv f t‖ ≤ (t ^ 2)⁻¹ * ‖c t‖ + t⁻¹ * ‖deriv c t‖ ∧
    (t ^ 2)⁻¹ * ‖c t‖ + t⁻¹ * ‖deriv c t‖ ≤ ((k : ℝ) + 2) * (t ^ (k + 2))⁻¹ := by
  intro f
  have hp := zero_lt_one.trans ht'
  have he : ∀ᶠ r in 𝓝 t, ∃ b > (0 : ℝ), θ r = b • triple 1 (f r) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht'] with r hr
    have hr' := zero_lt_one.trans hr
    refine ⟨r,hr',?_⟩
    have hv : r • f r = c r := smul_inv_smul₀ hr'.ne' _
    rw [(ht _ hr).2,← hv]
    ext i
    fin_cases i <;> simp [triple]
  have hder := (hasDerivAt_inv hp.ne').smul hd.differentiableAt.hasDerivAt
  obtain ⟨h₁,h₂⟩ := shear_sphere_deriv he (u := f) hder
  have hdf : deriv f t = t⁻¹ • deriv c t + (-(t ^ 2)⁻¹) • c t := hder.deriv
  refine ⟨h₁,hdf.symm ▸ h₂,?_,?_⟩
  · rw [hdf,add_comm ((t ^ 2)⁻¹ * _)]
    apply (norm_add_le _ _).trans_eq
    rw [norm_smul,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
  have ht₀ : t ≤ s t := (le_abs_self _).trans (root_scale hs t).2.2.1
  have hb : ‖c t‖ ≤ (t ^ k)⁻¹ := hn.trans_le
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le ht₀ _))
  have hdb : ‖deriv c t‖ ≤ t⁻¹ * (((k : ℝ)+1)*(t ^ k)⁻¹) := by
    rw [hd.deriv,norm_smul,Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul ?_ (((act A).le_opNorm _).trans
      (mul_le_mul (op_bound ha) hb (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ hp]
    nlinarith
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left hdb (by positivity))).trans_eq ?_
  rw [pow_add]
  field_simp
  ring

#print axioms sphere

/-- Proposition 9.6 (prop:metric), it:length. The improper integral
of t to the power −k−2 is the reciprocal of k+1. -/
theorem majorant (k : ℕ) :
    let g := fun t : ℝ ↦ t ^ (-((k : ℝ) + 2))
    IntegrableOn g (Ioi (1 : ℝ)) ∧ ∫ t in Ioi (1 : ℝ), g t = ((k : ℝ)+1)⁻¹ := by
  intro g
  have hp : -((k : ℝ) + 2) < -1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨integrableOn_Ioi_rpow_of_lt hp zero_lt_one,?_⟩
  unfold g
  rw [integral_Ioi_rpow_of_lt hp zero_lt_one,Real.one_rpow,
    show -((k : ℝ) + 2)+1 = -((k : ℝ)+1) by ring,neg_div_neg_eq,one_div]

#print axioms majorant

/-- Proposition 9.6 (prop:metric), it:length. Integrate the speed
using eq:escape-sphere and the evaluated power bound. -/
theorem length (k : ℕ) (h : ∀ t ∈ Ioi (1 : ℝ),
    ‖deriv (unitMap ∘ θ) t‖ ≤ ((k : ℝ) + 2) * (t ^ (k + 2))⁻¹) :
    IntegrableOn (fun t ↦ ‖deriv (unitMap ∘ θ) t‖) (Ioi (1 : ℝ)) := by
  apply ((majorant k).1.const_mul ((k : ℝ) + 2)).mono' (aestronglyMeasurable_deriv _ _).norm
  filter_upwards [ae_restrict_mem isOpen_Ioi.measurableSet] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _),Real.rpow_neg (zero_lt_one.trans ht).le,
    show ((k : ℝ) + 2) = ((k + 2:ℕ):ℝ) by simp, Real.rpow_natCast]
  simpa using h t ht

#print axioms length

end DefinableGradient.Examples.Escape
