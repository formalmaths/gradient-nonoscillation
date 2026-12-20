module

public import DefinableGradient.ReturnExclusionAtlasComponents

/-! # Regularity of the restricted band arrays -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) {U O : Set (Point (D.C.m + 1))}
    {ν : Point D.C.k × ℝ} {j : ℕ} {F : Fin j → Point (D.C.m + 1) × ℝ → ℝ}

/-- Proposition 6.8 (prop:return, eq:return-bands). Restrict the
definable scalar bands in Lemma 5.4 to the common open member. They
form a single definable C² array, also for zero bands. -/
theorem band_array {ρ : ℝ} (hd : D.C.S.DefSet O) (hs : O ⊆ U)
    (hF : ∀ i, ContDiffOn ℝ 2 (F i) (U ×ˢ Ioo 0 ρ) ∧
      Cap.DefGraph D.C.S (U ×ˢ Ioo 0 ρ) (singletonCoord ∘ F i)) :
    let H := O ×ˢ Ioo 0 ρ
    let G := fun z ↦ (WithLp.toLp 2 (fun i ↦ F i z) : Point j)
    (ContDiffOn ℝ 2 G H ∧ Cap.DefGraph D.C.S H G) ∧
    ∀ i, ContDiffOn ℝ 2 (F i) H ∧ Cap.DefGraph D.C.S H (singletonCoord ∘ F i) := by
  intro H G
  have hv := Atlas.cylinder_def D hd ρ
  have hh (i) := (hF i).1.mono (prod_mono_left (t := Ioo 0 ρ) hs)
  have hg (i) : Cap.DefGraph D.C.S H (singletonCoord ∘ F i) :=
    graph_iff.mpr (D.C.S.defMap_subset (Nat.succ_pos _) one_pos (graph_iff.mp (hF i).2)
      hv (image_mono (prod_mono_left hs)))
  refine ⟨⟨contDiffOn_euclidean.mpr hh,graph_iff.mpr ?_⟩,fun i ↦ ⟨hh i,hg i⟩⟩
  exact Levels.BandCells.array_def (Nat.succ_pos _) hv (fun i ↦ graph_iff.mp (hg i))

/-- Proposition 6.8 (prop:return, eq:return-cap-smooth). The selected
direction, covector and scaled transverse vector are the three
coordinates of the selected triple on a band. -/
theorem selected_data {ρ : ℝ} {f : AtlasInput D → AtlasTriple D}
    {g : Point (D.C.m + 1) × ℝ → ℝ} (hs : O ⊆ U)
    (hc : ContDiffOn ℝ 2 (fun z ↦ f (ν, z.1, g z)) (U ×ˢ Ioo 0 ρ)) :
    let H := O ×ˢ Ioo 0 ρ
    let X := fun z ↦ f (ν, z.1, g z)
    ContDiffOn ℝ 2 (fun z ↦ (X z).1) H ∧ ContDiffOn ℝ 2 (fun z ↦ (X z).2.1) H ∧
    ContDiffOn ℝ 2 (fun z ↦ (X z).2.2) H := by
  intro H X
  have h : ContDiffOn ℝ 2 X H := hc.mono (prod_mono_left hs)
  exact ⟨h.fst,h.snd.fst,h.snd.snd⟩

#print axioms band_array
#print axioms selected_data

end DefinableGradient.Polar.Exclusion
