module

public import DefinableGradient.ThresholdOrdered

/-! # Transfer of a threshold to the exterior filter -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

/-- Lemma 4.5 (nri:glorder:transfer, eq:exterior-sign). Transfer the
strict sign to the exterior filter, on the original polar preimage. -/
theorem transfer_original : TransferStatement := by
  intro C O hO ho f hc hf A Δ hΔ D hD hs hd
  obtain ⟨a,ha,G,hg,W,hw,_,hreg,hb,hbuf⟩ := Threshold.buffer C hD
  obtain ⟨H,hh,hHG,hdeep⟩ := Threshold.deep C hw ha hO hf hΔ hg hb (hbuf.trans hs)
  obtain ⟨haopen,hcΔ⟩ := Threshold.regular C ho hc hΔ
  let ξ := fun v ↦ C.ρ v - a (C.B v)
  have hj : H ⊆ C.𝓙 := hHG.trans (hb.trans inter_subset_left)
  have hξ : ContinuousOn ξ H :=
    (C.radii.2.1.mono hj).sub (hreg.continuousOn.comp
      ((Barrier.NoReturn.visits_data C.toNormal).2.continuousOn.fst.mono hj)
        (fun _ h ↦ (hb (hHG h)).2))
  have hmem (v) (hv : v ∈ H) (h : 0 ≤ ξ v) : v ∈ D :=
    hbuf ⟨hHG hv,(Threshold.cuts C ha (hj hv)).2 ((Threshold.cuts C ha (hj hv)).1.mpr h)⟩
  have hcut : C.cut a 1 ∈ C.exterior := by
    rcases mem_insert_iff.mp ha with rfl|ha
    · rw [C.cut_zero]
      exact C.inclusion C.visits.1
    exact Exterior.cut_mem C ha one_pos
  have hfilt := (exterior_original C).1.1
  have hB := hfilt.inter (C.inclusion hh) hcut
  have hpos {t} (ht : t ∈ H ∩ C.cut a 1) : 0 ≤ ξ t :=
    (Threshold.cuts C ha (hj ht.1)).1.mp ht.2
  apply Threshold.ordered C hh hB (fun v hv ↦ hs (hmem v hv.1 (hpos hv))) (hfilt.domain hO.2.2)
  intro s h₁ t h₂ hst hneg hplus
  apply Threshold.no_interval haopen hcΔ hs hd hξ hmem _ hst ⟨hpos h₁,hneg⟩ ⟨hpos h₂,hplus⟩
  intro v w hvw hi hv hw hle hl hr b h
  exact hbuf ⟨hHG (hi h),hdeep v w hvw hi hv hw hle hl hr h⟩

#print axioms transfer_original

end DefinableGradient.Excursions
