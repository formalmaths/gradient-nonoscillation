module

public import DefinableGradient.WorkOrderEndpoint

/-! # Absolute continuity and dominated convergence in the cost bound -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {s t R : ℝ} {u g w : ℝ → ℝ} {A : ℝ → Set ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-recovered).
The speed is integrable on the closed time interval. At interior
points one may use the ordinary derivative. The endpoint values
are irrelevant for integration. -/
theorem speed_integrable {m : ℕ} {z : ℝ → Point m} (hst : s < t)
    (hz : ContDiffOn ℝ 1 z (Icc s t)) :
    IntervalIntegrable (fun x ↦ ‖deriv z x‖) volume s t := by
  have hc := (hz.continuousOn_derivWithin (uniqueDiffOn_Icc hst) le_rfl).norm
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr
  refine ((hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro x hx
  dsimp only
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- Theorem 3.32 (nri:tilted:order, eq:work-recovered).
Integrate the almost-everywhere estimate using absolute continuity
of the Lipschitz clipped work. -/
theorem integrate_clipped (hst : s < t) {B : Set ℝ} (hB : MeasurableSet B)
    (hu : IntervalIntegrable u volume s t) (hg : IntervalIntegrable g volume s t)
    {K} (hl : LipschitzOnWith K w (Icc s t))
    (hd : ∀ᵐ x : ℝ, x ∈ Ioo s t →
      deriv w x ≤ -(1 / 16) * B.indicator u x + R * g x) :
    w t - w s ≤ -(1 / 16) * (∫ x in s..t, B.indicator u x) + R * (∫ x in s..t, g x) := by
  have hw : AbsolutelyContinuousOnInterval w s t :=
    LipschitzOnWith.absolutelyContinuousOnInterval (K := K) (by rwa [uIcc_of_le hst.le])
  have hI := intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) (f := B.indicator u) hst.le
  have hi := hI.mpr (((intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp hu).indicator hB)
  have h := intervalIntegral.integral_mono_ae_restrict hst.le hw.intervalIntegrable_deriv
    ((hi.const_mul (-(1/16))).add (hg.const_mul R)) (by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact (ae_restrict_iff' measurableSet_Ioo).mpr hd)
  rw [hw.integral_deriv_eq_sub,intervalIntegral.integral_add
    (hi.const_mul (-(1/16))) (hg.const_mul R),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  exact h

/-- Theorem 3.32 (nri:tilted:order, eq:work-recovered).
Dominated convergence on the open time interval. Every interior
time is eventually in the union of the retained sets. -/
theorem recover_speed (hst : s < t) (hu : IntervalIntegrable u volume s t)
    (hm : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), MeasurableSet (A δ))
    (ha : ∀ x ∈ Ioo s t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), x ∈ A δ) :
    Tendsto (fun δ ↦ ∫ x in s..t, (A δ).indicator u x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in s..t, u x)) := by
  simp only [intervalIntegral.integral_of_le hst.le,integral_Ioc_eq_integral_Ioo]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp hu
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖u x‖)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with δ hδ
    exact (hi.indicator (hm δ hδ)).aestronglyMeasurable
  · exact Eventually.of_forall fun δ ↦ Eventually.of_forall fun x ↦
      norm_indicator_le_norm_self _ _
  · exact hi.norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [ha x hx] with δ hδ
    exact (indicator_of_mem hδ u).symm

/-- Theorem 3.32 (nri:tilted:order, eq:work-recovered).
Pass both endpoints and the speed integral to the limit δ ↓ 0. -/
theorem recover_cost (hst : s < t)
    (hu : IntervalIntegrable u volume s t) (hg : IntervalIntegrable g volume s t)
    (hm : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), MeasurableSet (A δ))
    (ha : ∀ x ∈ Ioo s t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), x ∈ A δ)
    {B : ℝ} {F : ℝ → ℝ → ℝ}
    (herr : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ x ∈ Icc s t, |F δ x - w x| ≤ B * δ)
    (hd : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), (∃ K, LipschitzOnWith K (F δ) (Icc s t)) ∧
      ∀ᵐ x : ℝ, x ∈ Ioo s t →
        deriv (F δ) x ≤ -(1 / 16) * (A δ).indicator u x + R * g x) :
    w t - w s ≤ -(1 / 16) * (∫ x in s..t, u x) + R * (∫ x in s..t, g x) := by
  have hδ := Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)
  have hl (x) (hx : x ∈ Icc s t) :
      Tendsto (fun δ ↦ F δ x) (𝓝[>] (0 : ℝ)) (𝓝 (w x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have ht : Tendsto (fun δ ↦ B * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using
        (show Tendsto (fun x ↦ x) (𝓝[>] (0 : ℝ)) (𝓝 0) from
          nhdsWithin_le_nhds).const_mul B
    filter_upwards [hδ,ht.eventually (gt_mem_nhds he)] with δ h h'
    rw [Real.dist_eq]
    exact (herr δ h x hx).trans_lt h'
  apply le_of_tendsto_of_tendsto
    ((hl t (right_mem_Icc.mpr hst.le)).sub (hl s (left_mem_Icc.mpr hst.le)))
    (((recover_speed hst hu hm ha).const_mul (-(1/16))).add_const (R * ∫ x in s..t, g x))
  filter_upwards [hδ] with δ h
  obtain ⟨⟨_,hl'⟩,hder⟩ := hd δ h
  exact integrate_clipped hst (hm δ h) hu hg hl' hder

#print axioms recover_cost
#print axioms speed_integrable
#print axioms integrate_clipped
#print axioms recover_speed

end DefinableGradient.Levels.WorkOrder
