module

public import DefinableGradient.ClockBounds

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The integrated clock on the regular tail -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations.Clock
open Blocks

variable {n : ℕ} {x : ℝ → Point n} {μ τ : ℝ → ℝ} {O : Set ℝ} {c d : ℝ}

/-- Corollary 8.2 (nri:clocks, before eq:obs-fibres).
On the open oriented interval local absolute continuity gives continuity. -/
theorem path_continuous (ho : IsOpen O) (hx : LocAC x O) : ContinuousOn x O := by
  intro r hr
  obtain ⟨s, t, ⟨hs, ht⟩, hst⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hr)
  obtain ⟨a, ha, ha'⟩ := exists_between hs
  obtain ⟨b, hb, hb'⟩ := exists_between ht
  have hc := (hx a (hst ⟨ha, ha'.trans ht⟩) b (hst ⟨hs.trans hb, hb'⟩)
    (ha'.trans hb).le).continuousOn
  rw [uIcc_of_le (ha'.trans hb).le] at hc
  exact (hc.continuousAt (Icc_mem_nhds ha' hb)).continuousWithinAt

/-- Corollary 8.2 (nri:clocks, eq:obs-integrability to eq:obs-fibres).
Integrate only after passing beyond the last critical level. Keep
both the a.e. derivative on every compact subinterval and the precise
displacement estimate for every upper bound on the field speed. -/
theorem integrated (ho : IsOpen O) (hcv : Convex ℝ O)
    (hd : d ∈ O ∩ Ioi c) (hx : LocAC x O)
    (hm : AEMeasurable μ (volume.restrict O)) (hp : ∀ r ∈ O, 0 ≤ μ r)
    {V : Point n → Point n}
    (hv : ContinuousOn (V ∘ x) O)
    (hpos : ∀ r ∈ O ∩ Ioi c, 0 < ‖V (x r)‖)
    (hder : ∀ᵐ r : ℝ, r ∈ O → HasDerivAt x (μ r • V (x r)) r) :
    let P := O ∩ Ioi d
    let τ := fun t ↦ ∫ r in d..t, μ r
    ContinuousOn τ P ∧ MonotoneOn τ P ∧
    ∀ s ∈ P, ∀ t ∈ P, s ≤ t →
      AbsolutelyContinuousOnInterval τ s t ∧
      (∀ᵐ r : ℝ, r ∈ Icc s t → HasDerivAt τ (μ r) r) ∧
      ∀ M : ℝ, (∀ r ∈ Icc s t, ‖V (x r)‖ ≤ M) → ‖x t - x s‖ ≤ M * (τ t - τ s) := by
  intro P τ
  have hbound (s) (hs : s ∈ O ∩ Ioi c) (t) (ht : t ∈ O) (hst : s ≤ t) := by
    have hI := (convex_iff_ordConnected.mp hcv).out hs.1 ht
    exact clock_bounds (V := V ∘ x) (μ := μ) hst (hx _ hs.1 _ ht hst)
      (hder.mono fun _ h _h ↦ h (hI _h))
      (hm.mono_measure (Measure.restrict_mono hI le_rfl)) (fun _ h ↦ hp _ (hI h))
      (hv.mono hI) (fun _ h ↦ hpos _ ⟨hI h, lt_of_lt_of_le hs.2 h.1⟩)
  have hi (t) (ht : t ∈ P) : IntervalIntegrable μ volume d t :=
    (hbound d hd t ht.1 (le_of_lt ht.2)).1
  have hac (t) (ht : t ∈ P) : AbsolutelyContinuousOnInterval τ d t :=
    (hi t ht).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hsub (s t) (hs : s ∈ P) (ht : t ∈ P) (_hst : s ≤ t) : Icc s t ⊆ uIcc d t := by
    rw [uIcc_of_le (le_of_lt ht.2)]
    exact Icc_subset_Icc_left (le_of_lt hs.2)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((ho.inter isOpen_Ioi).mem_nhds hr)
    obtain ⟨t, hrt, htb⟩ := exists_between hab.2
    have ht : t ∈ P := hs ⟨hab.1.trans hrt, htb⟩
    have hcont := (hac t ht).continuousOn
    rw [uIcc_of_le (le_of_lt ht.2)] at hcont
    exact (hcont.continuousAt (Icc_mem_nhds hr.2 hrt)).continuousWithinAt
  · intro s hs t ht hst
    apply sub_nonneg.mp
    rw [show τ t - τ s = _ from intervalIntegral.integral_interval_sub_left (hi _ ht) (hi _ hs)]
    exact intervalIntegral.integral_nonneg hst
      (fun _ h ↦ hp _ ((convex_iff_ordConnected.mp hcv).out hs.1 ht.1 h))
  · intro s hs t ht hst
    refine ⟨(hac t ht).mono (by rw [uIcc_of_le hst]; exact hsub s t hs ht hst), ?_, ?_⟩
    · filter_upwards [(hi t ht).ae_hasDerivAt_integral] with r hr h
      exact hr (hsub _ _ hs ht hst h) d left_mem_uIcc
    · rw [show τ t - τ s = _ from intervalIntegral.integral_interval_sub_left (hi _ ht) (hi _ hs)]
      exact (hbound s ⟨hs.1, lt_trans hd.2 hs.2⟩ t ht.1 hst).2.2

#print axioms path_continuous
#print axioms integrated

end Observations.Clock

end DefinableGradient
