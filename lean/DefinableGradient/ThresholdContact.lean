module

public import DefinableGradient.ThresholdRegular
public import DefinableGradient.ZeroSet

/-! # First contact on a threshold interval -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Threshold
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable {A D H : Set ℝ} {Δ ξ : ℝ → ℝ} {s t : ℝ}

/-- Lemma 4.5 (nri:glorder:transfer, eq:threshold-first-zero).
Find an interior negative value, including when Δ vanishes on the
left endpoint. Compactness and the intermediate value theorem give
the first subsequent zero and strict negativity to its left. -/
theorem first_zero (ho : IsOpen A) (hc : ContDiffOn ℝ 1 Δ A) (hs : D ⊆ A)
    (hd : ∀ t ∈ D, Δ t = 0 → deriv Δ t < 0)
    (hst : s < t) (hi : Icc s t ⊆ D) (hl : Δ s ≤ 0) (hr : 0 ≤ Δ t) :
    ∃ v ∈ Ioo s t, ∃ w ∈ Ioc v t, Δ v < 0 ∧ IsLeast {b ∈ Icc v t | Δ b = 0} w ∧
      ∀ b ∈ Ico v w, Δ b < 0 := by
  have hsd := hi (left_mem_Icc.mpr hst.le)
  have hv : ∃ v ∈ Ioo s t, Δ v < 0 := by
    rcases hl.eq_or_lt with hz|hn
    · obtain ⟨ε,hε,_,ha⟩ := decrease ho hc hs hd s hsd hz
      obtain ⟨v,hsv,hv⟩ := exists_between (lt_min hst (lt_add_of_pos_right s hε))
      have h := ha (show s ∈ Ioo (s-ε) (s+ε) from ⟨by linarith,by linarith⟩)
        ⟨by linarith,hv.trans_le (min_le_right _ _)⟩ hsv
      exact ⟨v,⟨hsv,hv.trans_le (min_le_left _ _)⟩,h.trans_eq hz⟩
    have h := hc.continuousOn.continuousAt (ho.mem_nhds (hs hsd))
    have hev : ∀ᶠ v in 𝓝[>] s, Δ v < 0 :=
      (h.eventually (gt_mem_nhds hn)).filter_mono nhdsWithin_le_nhds
    obtain ⟨v,hv,hvt,hsv⟩ := (hev.and ((eventually_lt_nhds hst).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
    exact ⟨v,⟨hsv,hvt⟩,hv⟩
  obtain ⟨v,hv,hneg⟩ := hv
  have hcont := hc.continuousOn.mono ((Icc_subset_Icc hv.1.le le_rfl).trans (hi.trans hs))
  obtain ⟨u,hu,huz⟩ := intermediate_value_Icc hv.2.le hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hneg.le,hr⟩)
  obtain ⟨w,hw⟩ := (compact_zero_set isCompact_Icc hcont).exists_isLeast ⟨u,hu,huz⟩
  have hvw := hw.1.1.1.lt_of_ne (fun he ↦ hneg.ne (he.symm ▸ hw.1.2))
  refine ⟨v,hv,w,⟨hvw,hw.1.1.2⟩,hneg,hw,?_⟩
  intro b hb
  by_contra! hge
  have hsub := Icc_subset_Icc (le_refl v) (hb.2.le.trans hw.1.1.2)
  obtain ⟨z,hz,hzz⟩ := intermediate_value_Icc hb.1 (hcont.mono hsub)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hneg.le,hge⟩)
  exact (hz.2.trans_lt hb.2).not_ge (hw.2 ⟨hsub hz,hzz⟩)

/-- Lemma 4.5 (nri:glorder:transfer, eq:threshold-local). Immediately
to the left of the first zero, strict decrease forces positive values. -/
theorem local_sign (ho : IsOpen A) (hc : ContDiffOn ℝ 1 Δ A) (hs : D ⊆ A)
    (hd : ∀ t ∈ D, Δ t = 0 → deriv Δ t < 0)
    (hst : s < t) (hi : Icc s t ⊆ D) (hl : Δ s ≤ 0) : Δ t < 0 := by
  by_contra! hr
  obtain ⟨v,hv,w,hw,_,hz,hn⟩ := first_zero ho hc hs hd hst hi hl hr
  obtain ⟨ε,hε,_,ha⟩ := decrease ho hc hs hd w (hi ⟨(hv.1.trans hw.1).le,hw.2⟩) hz.1.2
  obtain ⟨b,hb,hbw⟩ := exists_between (max_lt hw.1 (sub_lt_self w hε))
  have h := ha (show b ∈ Ioo (w-ε) (w+ε) from
    ⟨(max_lt_iff.mp hb).2,by linarith⟩)
    ⟨by linarith,by linarith⟩ hbw
  exact (hn b ⟨(max_le_iff.mp hb.le).1,hbw⟩).not_ge (hz.1.2.ge.trans h.le)

#print axioms first_zero
#print axioms local_sign

end DefinableGradient.Excursions.Threshold
