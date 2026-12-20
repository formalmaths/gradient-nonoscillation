module

public import DefinableGradient.AtlasSelector

/-! # The joint selector on the entire attained range -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Atlas
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels Levels.Choice WithLp
variable (D : CapData) {ν : Point D.C.k × ℝ}

local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "ρ" => (κ + 1 + (μ + 1))
local notation "δ" => (κ + (μ + κ))

/-- Lemma 5.4 (lem:cap-atlas). Definability in ordered coordinates is
exactly definability of the joint graph used in the statement. -/
theorem graph_iff {n : ℕ} (f : AtlasInput D → Point n) :
    AtlasGraph D f ↔ D.C.S.DefMap {x | read D x ∈ D.attained} (f ∘ read D) := by
  have he : {x | read D x ∈ D.attained} = input D '' D.attained := by
    ext x
    exact ⟨fun hx ↦ ⟨_,hx,input_read D x⟩,
      by rintro ⟨z,hz,rfl⟩; simpa only [mem_ofPred_eq,read_input] using hz⟩
  rw [he,OMinimal.DefMap,image_image]
  simp only [Function.comp_apply,read_input]
  rfl

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-selected, eq:cap-lex). The graph
of the minimum is the feasible graph with all losing pairs removed.
Use the graph argument of 3.19 for this single joint selection. -/
theorem selector_def : AtlasGraph D (triple ∘ selector D) := by
  let T := {x | read D x ∈ D.attained}
  have hs : feasible D ⊆ image2 concatenate T (univ : Set (Point δ)) := by
    exact fun x hx ↦ ⟨_,hx.1,_,mem_univ _,split_coords x⟩
  apply (graph_iff D _).mpr
  apply Minimum.selection_def D.C.S hs (objective_def D)
  intro x hx
  obtain ⟨z,rfl⟩ : ∃ z, input D z = x := ⟨_,input_read D x⟩
  have hz : z ∈ D.attained := by simpa only [T,mem_ofPred_eq,read_input] using hx
  obtain ⟨hp,hq⟩ := selected_lex D hz
  simp only [Function.comp_apply,read_input]
  refine ⟨(at_triple D z _).1.mpr ⟨hz,hp⟩,?_⟩
  intro v hv
  obtain ⟨p,rfl⟩ : ∃ p : AtlasTriple D, triple p = v := ⟨_,triple_read v⟩
  have hh := hq p ((at_triple D z p).1.mp hv).2
  rw [← (at_triple D z (selector D z)).2,← (at_triple D z p).2] at hh
  exact hh

#print axioms graph_iff
#print axioms selector_def

end DefinableGradient.Bands.Atlas
