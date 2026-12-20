module

public import DefinableGradient.ReturnExclusionSectionObservations
public import DefinableGradient.ReturnExclusionFiniteAtlas

/-! # Energy bands on the observation domain -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) {ι : Type} {A : Set (Point (D.C.m + 1))}
    {f : AtlasInput D → AtlasTriple D} {p : ι → Point D.C.k × ℝ}
    {G : ι → Point (D.C.m + 1) × ℝ → ℝ} {hν : ∀ i, p i ∈ D.parameters}
    (B : ∀ i, BandData D f (hν i) A (G i))
local notation "ℓ" => (D.C.m + 1)

include B in
/-- Proposition 6.8 (prop:return, eq:return-work-rows).
Restrict all band graphs to the observation domain. This uses
only its definability and inclusion, since O need not be a
retained polar member. -/
theorem work_bands {O : Set (Point (D.C.m + 1))} {ρ : ℝ}
    (hr : ∀ i, (p i).2 = ρ) (hd : D.C.S.DefSet O) (hs : O ⊆ A) :
    ∀ i, ContDiffOn ℝ 2 (G i) (O ×ˢ Ioo 0 ρ) ∧
      Cap.DefGraph D.C.S (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ G i) ∧
      ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ G i (y, t)) s := by
  intro i
  rw [← hr i]
  let T := (B i).band
  have h : O ×ˢ Ioo 0 (p i).2 ⊆ A ×ˢ Ioo 0 (p i).2 := prod_mono_left hs
  refine ⟨T.regular.1.mono h, ?_, fun y hy s ht ↦ (T.derivatives y (hs hy) s ht).2.1⟩
  exact graph_iff.mpr (D.C.S.defMap_subset (Nat.succ_pos _) one_pos
    (graph_iff.mp T.regular.2.1) (Atlas.cylinder_def D hd _) (image_mono h))

#print axioms work_bands

end DefinableGradient.Polar.Exclusion
