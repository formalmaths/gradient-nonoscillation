module

public import DefinableGradient.WorkPrimitiveExhaustion
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # The integral of the absolute derivative on each component -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

open intervalIntegral

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-variation), use the
intermediate value theorem on J and integrate with its fixed sign. -/
theorem segment_variation {g : ℝ → ℝ} {J : Set ℝ} {M l h : ℝ}
    (hc : ContDiffOn ℝ 1 g (Ioo 0 1)) (hm : MapsTo g (Ioo 0 1) (Ioc 0 M))
    (hj : IsConnected J) (hs : J ⊆ {v ∈ Ioo 0 1 | deriv g v ≠ 0})
    (hl : l ∈ J) (hh : h ∈ J) (hlt : l ≤ h) :
    (∫ v in l..h, |deriv g v|) = |g h - g l| ∧ |g h - g l| ≤ M := by
  have hsub : J ⊆ Ioo 0 1 := fun _ h ↦ (hs h).1
  have hcont := (hc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub
  have hu : uIcc l h ⊆ J := hj.isPreconnected.convex.ordConnected.uIcc_subset hl hh
  have hd (x) (hx : x ∈ uIcc l h) : DifferentiableAt ℝ g x :=
    (hc.contDiffAt (isOpen_Ioo.mem_nhds (hsub (hu hx)))).differentiableAt one_ne_zero
  have hft := integral_deriv_eq_sub hd (hcont.mono hu).intervalIntegrable
  have hp : 0 ≤ ∫ v in l..h, |deriv g v| := integral_nonneg hlt (fun _ _ ↦ abs_nonneg _)
  constructor
  · have sign : (∀ v ∈ J, 0 ≤ deriv g v) ∨ (∀ v ∈ J, deriv g v ≤ 0) := by
      by_contra! h
      obtain ⟨⟨a,ha,hna⟩,b,hb,hpb⟩ := h
      obtain ⟨x,hx,hz⟩ := hj.isPreconnected.intermediate_value ha hb hcont
        (show (0 : ℝ) ∈ Icc (deriv g a) (deriv g b) from ⟨hna.le,hpb.le⟩)
      exact (hs hx).2 hz
    rw [← hft,← abs_of_nonneg hp]
    rcases sign with hpos | hneg
    · rw [integral_congr (g := deriv g) (fun v hv ↦ abs_of_nonneg (hpos v (hu hv)))]
    · rw [integral_congr (g := fun v ↦ -deriv g v)
        (fun v hv ↦ abs_of_nonpos (hneg v (hu hv))),intervalIntegral.integral_neg,abs_neg]
  · obtain ⟨hl₀,hlM⟩ := hm (hsub hl)
    obtain ⟨hh₀,hhM⟩ := hm (hsub hh)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-variation), the
absolute vertical derivative has integral at most M on a whole component. -/
theorem interval_variation {g : ℝ → ℝ} {J : Set ℝ} {M : ℝ}
    (hc : ContDiffOn ℝ 1 g (Ioo 0 1)) (hm : MapsTo g (Ioo 0 1) (Ioc 0 M))
    (ho : IsOpen {v ∈ Ioo 0 1 | deriv g v ≠ 0})
    (hj : J ∈ connectedComponentIn {v ∈ Ioo 0 1 | deriv g v ≠ 0} ''
      {v ∈ Ioo 0 1 | deriv g v ≠ 0}) :
    IntegrableOn (fun v ↦ |deriv g v|) J ∧ (∫ v in J, |deriv g v|) ≤ M := by
  obtain ⟨hs,hj',he⟩ := component_interval ho (fun _ h ↦ h.1) hj
  have hcont := (hc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).abs.mono
    (show J ⊆ Ioo 0 1 from fun _ h ↦ (hs h).1)
  obtain ⟨x,hx⟩ := hj'.nonempty
  have hv := hm (hs hx).1
  rw [he]
  apply extend_open_bound (hv.1.le.trans hv.2) (by rwa [← he]) (fun _ ↦ abs_nonneg _)
  intro l h hl hh hlh
  have hu : Icc l h ⊆ J := by rw [he]; exact Icc_subset_Ioo hl hh
  have hv' := segment_variation hc hm hj' hs (hu (left_mem_Icc.mpr hlh))
    (hu (right_mem_Icc.mpr hlh)) hlh
  exact hv'.1.trans_le hv'.2

#print axioms segment_variation
#print axioms interval_variation

end DefinableGradient.Levels.WorkPrimitive
