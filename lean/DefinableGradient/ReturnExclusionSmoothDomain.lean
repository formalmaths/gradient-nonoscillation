module

public import DefinableGradient.ReturnExclusionSmoothPositive

/-! # Joint definability of the smooth slices -/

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

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). A single
test for all cap parameters and energy points. The ball and the
differentiability tests vary only the base and energy coordinates. -/
theorem smoothSlice_def (hS : AtlasGraph D (singletonCoord ∘ S)) :
    D.C.S.DefSet ((fun z : AtlasInput D ↦ concatenate (Cap.pair z.1) (Cap.pair z.2)) ''
      {z | z.2 ∈ smoothSlice D S z.1}) := by
  obtain ⟨f,hf,he⟩ := label_extension D hS
  have ht := Smooth.positive_test (p := κ+1) (Nat.succ_pos μ)
    (A := A₀) (Atlas.attained_def D) hf (Cap.pair ((0 : Point μ),1))
  change D.C.S.DefSet (Atlas.input D '' {z | z.2 ∈ smoothSlice D S z.1})
  apply iff_test ht
  intro x
  have hi : Function.Surjective (Atlas.input D) := fun x ↦ ⟨_,Atlas.input_read D x⟩
  obtain ⟨⟨ν,z⟩,rfl⟩ := hi x
  have hin : Function.Injective (Atlas.input D) := Function.LeftInverse.injective
    (Atlas.read_input D)
  change _ ↔ Atlas.input D (ν,z) ∈ Atlas.input D '' {z | z.2 ∈ smoothSlice D S z.1}
  rw [hin.mem_set_image]
  change _ ↔ z ∈ smoothSlice D S ν
  let g := fun v : Point (μ+1) ↦ f (concatenate (Cap.pair ν) v)
  have he' : ∀ w ∈ {w | (ν,w) ∈ D.attained}, g (Cap.pair w) = S (ν,w) :=
    fun w h ↦ he _ h
  unfold smoothSlice
  rw [Smooth.packed_iff (f := g) he']
  simp only [Atlas.input,fstCoord_concat,last_concat,mem_preimage,Atlas.read,read_pair,
    mem_ofPred_eq,g,Smooth.translate]

#print axioms smoothSlice_def

end DefinableGradient.Polar.Exclusion
