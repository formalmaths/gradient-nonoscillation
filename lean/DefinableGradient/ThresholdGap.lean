module

public import DefinableGradient.ThresholdPairs

/-! # The open gap between the minimizing endpoints -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Threshold
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable {A D H : Set ℝ} {Δ ξ : ℝ → ℝ} {s t : ℝ}

/-- Lemma 4.5 (nri:glorder:transfer, eq:threshold-gap). Any interior
point of the unit cut would shorten the minimizing pair on one side.
The intermediate value theorem then pins both ends to ξ = 0. -/
theorem gap (hξ : ContinuousOn ξ (Icc s t)) {v w : ℝ} (hp : (v, w) ∈ pairs ξ Δ s t)
    (hmin : IsLeast ((fun p ↦ p.2 - p.1) '' pairs ξ Δ s t) (w - v)) :
    (∀ b ∈ Ioo v w, ξ b < 0) ∧ ξ v = 0 ∧ ξ w = 0 ∧ IsGreatest (ξ '' Icc v w) 0 := by
  obtain ⟨⟨hv,hv₀,hvΔ⟩,⟨hw,hw₀,hwΔ⟩,hvw⟩ := hp
  change v < w at hvw
  have hs := Icc_subset_Icc hv.1 hw.2
  change Icc v w ⊆ Icc s t at hs
  have hn (b) (hb : b ∈ Ioo v w) : ξ b < 0 := by
    by_contra! hge
    have hbx := hs (Ioo_subset_Icc_self hb)
    rcases le_total (Δ b) 0 with hl|hr
    · have h : (b, w) ∈ pairs ξ Δ s t :=
        ⟨⟨hbx,hge,hl⟩,⟨hw,hw₀,hwΔ⟩,hb.2⟩
      exact (sub_lt_sub_left hb.1 w).not_ge (hmin.2 (mem_image_of_mem _ h))
    have h : (v, b) ∈ pairs ξ Δ s t :=
      ⟨⟨hv,hv₀,hvΔ⟩,⟨hbx,hge,hr⟩,hb.1⟩
    exact (sub_lt_sub_right hb.2 v).not_ge (hmin.2 (mem_image_of_mem _ h))
  obtain ⟨b,hvb,hbw⟩ := exists_between hvw
  have hb := hn b ⟨hvb,hbw⟩
  have hvz : ξ v = 0 := by
    obtain ⟨x,hx,hxz⟩ := intermediate_value_Icc' hvb.le
      (hξ.mono ((Icc_subset_Icc le_rfl hbw.le).trans hs))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hb.le,hv₀⟩)
    have hx' : v = x := hx.1.eq_of_not_lt fun h ↦
      (hn x ⟨h,hx.2.trans_lt hbw⟩).ne hxz
    exact (congrArg ξ hx').trans hxz
  have hwz : ξ w = 0 := by
    obtain ⟨x,hx,hxz⟩ := intermediate_value_Icc hbw.le
      (hξ.mono ((Icc_subset_Icc hvb.le le_rfl).trans hs))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hb.le,hw₀⟩)
    have hx' : x = w := hx.2.eq_of_not_lt fun h ↦
      (hn x ⟨hvb.trans_le hx.1,h⟩).ne hxz
    exact (congrArg ξ hx'.symm).trans hxz
  refine ⟨hn,hvz,hwz,⟨v,left_mem_Icc.mpr hvw.le,hvz⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rcases hx.1.eq_or_lt with rfl|hl
  · exact hvz.le
  rcases hx.2.eq_or_lt with rfl|hr
  · exact hwz.le
  exact (hn x ⟨hl,hr⟩).le

#print axioms gap

end DefinableGradient.Excursions.Threshold
