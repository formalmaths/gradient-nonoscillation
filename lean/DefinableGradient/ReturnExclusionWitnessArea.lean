module

public import DefinableGradient.ReturnExclusionWorkApply
public import DefinableGradient.ReturnHeightAreaImage
public import DefinableGradient.ReturnCutOriginal

/-! # The discarded radii and the one-dimensional area bound -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

variable {k : ℕ} {u : ℝ → ℝ} {ω : ℝ → Point k} {s t : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-discard). On the two
closed legs remove critical times and excessive angular speeds. -/
def discard (u : ℝ → ℝ) (ω : ℝ → Point k) (T : Set ℝ) :=
  {r ∈ T | deriv u r = 0 ∨ |deriv u r| < ‖deriv ω r‖}

/-- Proposition 6.8 (prop:return, eq:return-discard). The area
bound uses the absolute Jacobian in one dimension, also covering
the points where the scalar derivative vanishes. -/
theorem discard_area {T : Set ℝ} (hm : MeasurableSet T)
    (hu : ∀ r ∈ T, DifferentiableAt ℝ u r) :
    MeasurableSet (discard u ω T) ∧
    volume (u '' discard u ω T) ≤ ∫⁻ r in discard u ω T, ENNReal.ofReal |deriv u r| := by
  have h : MeasurableSet (discard u ω T) :=
    hm.inter ((measurableSet_eq_fun (measurable_deriv u) measurable_const).union
      (measurableSet_lt (measurable_deriv u).norm (measurable_deriv ω).norm))
  refine ⟨h,?_⟩
  have hd : ∀ r ∈ discard u ω T, HasFDerivWithinAt u (fderiv ℝ u r) (discard u ω T) r :=
    fun r hr ↦ (hu _ hr.1).hasFDerivAt.hasFDerivWithinAt
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume h hd).trans (le_of_eq ?_)
  apply setLIntegral_congr_fun h
  intro r _
  change ENNReal.ofReal |LinearMap.det (fderiv ℝ u r).toLinearMap| = _
  rw [LinearMap.det_ring]
  rfl

/-- Proposition 6.8 (prop:return, eq:return-discard). Compare the
absolute derivative on the discarded set with the angular speed
and integrate over the entire excursion. -/
theorem discard_bound {T : Set ℝ} (hm : MeasurableSet T) (hst : s ≤ t)
    (hs : T ⊆ Icc s t) (hu : ∀ r ∈ Icc s t, DifferentiableAt ℝ u r)
    (hω : ContinuousOn (deriv ω) (Icc s t)) :
    volume (u '' discard u ω T) ≤ ENNReal.ofReal (∫ r in s..t, ‖deriv ω r‖) := by
  obtain ⟨hd,h⟩ := discard_area (ω := ω) hm (fun r hr ↦ hu r (hs hr))
  rw [intervalIntegral.integral_of_le hst, setIntegral_congr_set Ioc_ae_eq_Icc,
    ofReal_integral_eq_lintegral_ofReal (hω.norm.integrableOn_Icc)
      (Eventually.of_forall fun r ↦ norm_nonneg (deriv ω r))]
  refine h.trans (le_trans ?_ (lintegral_mono_set
    (show discard u ω T ⊆ Icc s t from fun _ h ↦ hs h.1)))
  apply setLIntegral_mono' hd
  intro r hr
  apply ENNReal.ofReal_le_ofReal
  rcases hr.2 with h₀|h₀
  · rw [h₀,abs_zero]
    exact norm_nonneg _
  · exact h₀.le

#print axioms discard
#print axioms discard_area
#print axioms discard_bound


end DefinableGradient.Polar.Exclusion
