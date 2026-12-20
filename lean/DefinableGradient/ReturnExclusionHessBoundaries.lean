module

public import DefinableGradient.ReturnExclusionHessIndex
public import DefinableGradient.ReturnExclusionHessFamily

/-! # The common open member and indexed boundary sections -/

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

/-- Proposition 6.8 (prop:return, eq:return-boundaries to eq:return-graphs).
One enumeration serves for all bands. Use the positive boundary
condition before forming the decision tests. -/
theorem boundaries {Y ρ : ℝ} (hY : 0 < Y) (hr : ∀ j, (p j).2 = ρ)
    (hA : A ∈ D.C.polarFamily) (ha : IsOpen A) :
    ∃ W ∈ D.C.polarFamily, IsOpen W ∧ W ⊆ A ∧
    ∃ (I : Set ℕ+) (α : ℕ+ → Point ℓ → ℝ), I.Finite ∧
      (∀ j, ∀ i ∈ I, ContDiffOn ℝ 2 (α i) W ∧ MapsTo (α i) W (Ioo 0 (p j).2) ∧
        D.C.S.DefScalar W (α i)) ∧
      ∀ j, ∀ y ∈ W, frontier (signSet (B j).band Y 1 y) ∩ Ioo 0 (p j).2 ⊆
        (fun i ↦ α i y) '' I := by
  obtain ⟨W, hW, ho, hs, H, hf, hα, hb⟩ := family D B hY hr hA ha
  obtain ⟨I, α, _, hI, h⟩ := enumerate hf
  refine ⟨W, hW, ho, hs, I, α, hI, ?_, ?_⟩
  · intro j i hi
    rw [hr j]
    exact hα _ (h.mapsTo hi)
  · intro j y hy
    rw [hr j]
    intro s hmem
    obtain ⟨u, hu, rfl⟩ := hb j y hy hmem
    obtain ⟨i, hi, rfl⟩ := h.surjOn hu
    exact ⟨i, hi, rfl⟩

#print axioms boundaries

end Hess

end DefinableGradient.Polar.Exclusion
