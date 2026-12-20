module

public import DefinableGradient.ReturnExclusionHessOne
public import DefinableGradient.ReturnExclusionBand

/-! # A common finite set of positive boundary sections -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Hess
variable (D : CapData) {ι : Type} [Finite ι] {A : Set (Point (D.C.m + 1))}
    {f : AtlasInput D → AtlasTriple D} {p : ι → Point D.C.k × ℝ}
    {G : ι → Point (D.C.m + 1) × ℝ → ℝ} {hν : ∀ i, p i ∈ D.parameters}
    (B : ∀ i, BandData D f (hν i) A (G i))
local notation "ℓ" => (D.C.m + 1)

/-- Proposition 6.8 (prop:return, eq:return-boundaries).
Intersect the open restrictions of all the bands and take the union
of the boundary sections. Each section takes values in the same
interval because all selected caps have the same radius. -/
theorem family {Y ρ : ℝ} (hY : 0 < Y) (hr : ∀ j, (p j).2 = ρ)
    (hA : A ∈ D.C.polarFamily) (ha : IsOpen A) :
    ∃ W ∈ D.C.polarFamily, IsOpen W ∧ W ⊆ A ∧
    ∃ H : Set (Point ℓ → ℝ), H.Finite ∧
      (∀ α ∈ H, ContDiffOn ℝ 2 α W ∧ MapsTo α W (Ioo 0 ρ) ∧ D.C.S.DefScalar W α) ∧
      ∀ i, ∀ y ∈ W, frontier (signSet (B i).band Y 1 y) ∩ Ioo 0 ρ ⊆ (fun α ↦ α y) '' H := by
  choose V hV hv _ Z hf hz hb using fun i ↦ one (B i).band hY
  obtain ⟨hw, ho⟩ := polar_intersection D hA ha hV hv
  let W := A ∩ ⋂ i, V i
  have hs (i) : W ⊆ V i := fun _ hy ↦ mem_iInter.mp hy.2 i
  refine ⟨W, hw, ho, inter_subset_left, ⋃ i, Z i, finite_iUnion hf, ?_, ?_⟩
  · intro α hα
    obtain ⟨i, hi⟩ := mem_iUnion.mp hα
    obtain ⟨hc, hm, hd⟩ := hz i α hi
    rw [← hr i]
    exact ⟨hc.mono (hs i), hm.mono_left (hs i),
      D.C.S.defMap_subset (Nat.succ_pos _) one_pos hd hw.2.1 (hs i)⟩
  · intro i y hy
    rw [← hr i]
    exact (hb i y (hs i hy)).trans (image_mono (fun _ hu ↦ mem_iUnion.mpr ⟨i, hu⟩))

#print axioms family

end Hess

end DefinableGradient.Polar.Exclusion
