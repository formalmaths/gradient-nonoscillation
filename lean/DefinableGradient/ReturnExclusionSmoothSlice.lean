module

public import DefinableGradient.ReturnExclusionSmoothTest

/-! # The positive smooth domain at a cap parameter -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "ρ" => (κ + 1 + (μ + 1))
local notation "A₀" => (Atlas.read D ⁻¹' D.attained)

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). For a
fixed cap use only the attained energies of that cap and the
corresponding restriction of the joint label. -/
def smoothSlice (S : AtlasInput D → ℝ) (ν : Point D.C.k × ℝ) :=
  smoothDomain {z | (ν, z) ∈ D.attained} (fun z ↦ S (ν, z))

/-- Proposition 6.8 (prop:return, eq:return-balls). Supply a single
definable function on the joint coordinate space for tests on balls
entirely contained in an attained fiber. -/
theorem label_extension (hS : AtlasGraph D (singletonCoord ∘ S)) :
    ∃ f : Point ρ → ℝ, D.C.S.DefScalar univ f ∧
      ∀ z ∈ D.attained, f (Atlas.input D z) = S z := by
  refine ⟨(A₀).indicator (S ∘ Atlas.read D),Smooth.extension
    (Nat.add_pos_left (Nat.succ_pos _) _) (Atlas.attained_def D)
      ((Atlas.graph_iff D _).mp hS),?_⟩
  intro z hz
  have h : Atlas.input D z ∈ A₀ := by
    change Atlas.read D (Atlas.input D z) ∈ D.attained
    rwa [Atlas.read_input]
  rw [indicator_of_mem h,Function.comp_apply,Atlas.read_input]

#print axioms smoothSlice
#print axioms label_extension

end DefinableGradient.Polar.Exclusion
