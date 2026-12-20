module

public import DefinableGradient.ObservationOriginalAC

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # The positive minimum and the clock bound -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations.Clock
open Blocks

open intervalIntegral
variable {n : ℕ} {s t : ℝ} {x V : ℝ → Point n} {μ : ℝ → ℝ}

/-- Corollary 8.2 (nri:clocks, eq:obs-integrability and eq:obs-primitive).
Apply the absolutely continuous fundamental theorem in each coordinate. -/
theorem ac_increment (hst : s ≤ t) (hx : AbsolutelyContinuousOnInterval x s t)
    (hd : ∀ᵐ r : ℝ, r ∈ Icc s t → HasDerivAt x (V r) r) :
    IntervalIntegrable V volume s t ∧ (∫ r in s..t, V r) = x t - x s := by
  let π : Fin n → Point n →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hi (i : Fin n) : IntervalIntegrable (fun r ↦ π i (V r)) volume s t ∧
      (∫ r in s..t, π i (V r)) = π i (x t - x s) := by
    have hc := (π i).lipschitzWith.comp_absolutelyContinuousOnInterval hx
    have he : ∀ᵐ r : ℝ, r ∈ uIoc s t → deriv (π i ∘ x) r = π i (V r) := by
      filter_upwards [hd] with r hr
      rw [uIoc_of_le hst]
      intro h
      exact ((π i).hasFDerivAt.comp_hasDerivAt r (hr (Ioc_subset_Icc_self h))).deriv
    refine ⟨hc.intervalIntegrable_deriv.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr he), ?_⟩
    rw [← integral_congr_ae he, hc.integral_deriv_eq_sub, map_sub]
    rfl
  have hv : IntervalIntegrable V volume s t :=
    intervalIntegrable_iff.mpr (Integrable.of_eval_piLp fun i ↦ intervalIntegrable_iff.mp (hi i).1)
  refine ⟨hv, PiLp.ext fun i ↦ ?_⟩
  exact ((π i).intervalIntegral_comp_comm hv).symm.trans (hi i).2

/-- Corollary 8.2 (nri:clocks, eq:obs-integrability and eq:obs-fibres).
Use the strictly positive minimum of the field speed to get integrability
of the rate. Use its maximum on the same interval to bound displacement. -/
theorem clock_bounds (hst : s ≤ t) (hx : AbsolutelyContinuousOnInterval x s t)
    (hd : ∀ᵐ r : ℝ, r ∈ Icc s t → HasDerivAt x (μ r • V r) r)
    (hm : AEMeasurable μ (volume.restrict (Icc s t))) (hp : ∀ r ∈ Icc s t, 0 ≤ μ r)
    (hc : ContinuousOn V (Icc s t)) (hne : ∀ r ∈ Icc s t, 0 < ‖V r‖) :
    IntervalIntegrable μ volume s t ∧
    (∃ a ∈ Icc s t, IsMinOn (fun r ↦ ‖V r‖) (Icc s t) a ∧ 0 < ‖V a‖ ∧
      ‖V a‖ * (∫ r in s..t, μ r) ≤ ∫ r in s..t, ‖deriv x r‖) ∧
    ∀ M : ℝ, (∀ r ∈ Icc s t, ‖V r‖ ≤ M) →
      ‖x t - x s‖ ≤ M * (∫ r in s..t, μ r) := by
  obtain ⟨hi, he⟩ := ac_increment hst hx hd
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst) hc.norm
  have ha' := hne _ ha
  have hle (r) (hr : r ∈ Icc s t) : ‖V a‖ * μ r ≤ ‖μ r • V r‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hp _ hr), mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin hr) (hp _ hr)
  have hμ : IntervalIntegrable μ volume s t := by
    apply (hi.norm.const_mul ‖V a‖⁻¹).mono_fun'
    · rw [uIoc_of_le hst]
      exact (hm.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).aestronglyMeasurable
    rw [uIoc_of_le hst]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h := Ioc_subset_Icc_self hr
    exact (Real.norm_of_nonneg (hp _ h)).trans_le ((le_inv_mul_iff₀ ha').mpr (hle r h))
  refine ⟨hμ, ⟨a, ha, hmin, ha', ?_⟩, ?_⟩
  · have heq : ∀ᵐ r : ℝ, r ∈ uIoc s t → ‖deriv x r‖ = ‖μ r • V r‖ := by
      rw [uIoc_of_le hst]
      filter_upwards [hd] with r hr h using congrArg norm (hr (Ioc_subset_Icc_self h)).deriv
    rw [integral_congr_ae heq, ← intervalIntegral.integral_const_mul]
    exact integral_mono_on hst (hμ.const_mul _) hi.norm hle
  · intro M hM
    rw [← he, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm hst).trans (integral_mono_on hst hi.norm
      (hμ.const_mul M) ?_)
    intro r hr
    rw [norm_smul, Real.norm_of_nonneg (hp _ hr), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ hr) (hp _ hr)

#print axioms ac_increment
#print axioms clock_bounds

end Observations.Clock

end DefinableGradient
