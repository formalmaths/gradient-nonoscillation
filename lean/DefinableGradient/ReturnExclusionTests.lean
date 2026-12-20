module

public import DefinableGradient.ReturnExclusionSections

/-! # A common graph family and simultaneous decisions -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) {ι : Type} {A W : Set (Point (D.C.m + 1))}
    {f : AtlasInput D → AtlasTriple D} {p : ι → Point D.C.k × ℝ}
    {G : ι → Point (D.C.m + 1) × ℝ → ℝ} {hν : ∀ i, p i ∈ D.parameters}
    {I : Set ℕ+} {α : ℕ+ → Point (D.C.m + 1) → ℝ}
    (B : ∀ i, BandData D f (hν i) A (G i))
    (hW : W ∈ D.C.polarFamily) (hw : IsOpen W) (hs : W ⊆ A)
    (hI : I.Finite)
    (hα : ∀ j, ∀ i ∈ I, ContDiffOn ℝ 2 (α i) W ∧ MapsTo (α i) W (Ioo 0 (p j).2) ∧
      D.C.S.DefScalar W (α i))

/-- Proposition 6.8 (prop:return, eq:return-graphs and eq:return-tests).
The restricted sections share the same open base O₃ and enumeration. -/
abbrev groupSections : ι → Sections :=
  fun i ↦ sections (B i).band hW hw hs hI (hα i)

/-- Proposition 6.8 (prop:return, eq:return-graphs). The section graphs
are C² by composition. Their definability follows by the substitution
used for Lemma 5.10. Both endpoint graphs are already C². -/
theorem graph_regular (j : ι) :
    let T := groupSections D B hW hw hs hI hα
    (T j).graphs.Finite ∧
    ∀ g ∈ (T j).graphs, ContDiffOn ℝ 2 g W ∧ D.C.S.DefScalar W g := by
  let T := groupSections D B hW hw hs hI hα
  refine ⟨((T j).finite.image _).union
    (((finite_singleton (T j).radius).insert 0).image _),fun g hg ↦ ?_⟩
  refine ⟨?_,(Decision.graph_data (T j) hg).2⟩
  rcases hg with ⟨i,hi,rfl⟩|⟨r,hr,rfl⟩
  · obtain ⟨hc,hm,_⟩ := hα j i hi
    exact (T j).regular.1.comp (contDiffOn_id.prodMk hc) (fun _ h ↦ ⟨h,hm h⟩)
  · exact ((T j).ends r hr).1

/-- Proposition 6.8 (prop:return, eq:return-graphs through eq:return-tests).
Take the finite union of graph families. Intersect the open members
from Lemma 5.10(i) to decide every test on a common O₄. -/
theorem tests [Finite ι] :
    let T := groupSections D B hW hw hs hI hα
    let 𝒢 := ⋃ j, (T j).graphs
    𝒢.Finite ∧
    (∀ g ∈ 𝒢, ContDiffOn ℝ 2 g W ∧ D.C.S.DefScalar W g) ∧
    (∀ j, (T j).tests.Finite ∧ ∀ t ∈ (T j).tests, t ⊆ W ∧ D.C.S.DefSet t) ∧
    ∃ U ∈ D.C.polarFamily, IsOpen U ∧ U ⊆ W ∧
      ∀ j, ∀ t ∈ (T j).tests, U ⊆ t ∨ U ∩ t = ∅ := by
  let T := groupSections D B hW hw hs hI hα
  have hg := graph_regular D B hW hw hs hI hα
  refine ⟨finite_iUnion fun j ↦ (hg j).1,?_,fun j ↦
    ⟨tests_finite (T j),Decision.tests_data (T j)⟩,?_⟩
  · intro g h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact (hg j).2 g hj
  · have hper (j : ι) : ∃ U ∈ D.C.polarFamily, IsOpen U ∧ U ⊆ W ∧
        ∀ t ∈ (T j).tests, U ⊆ t ∨ U ∩ t = ∅ := (decisions_original (T j)).1
    choose U hu ho _ hdec using hper
    obtain ⟨hmem,hopen⟩ := polar_intersection D hW hw hu ho
    refine ⟨_,hmem,hopen,inter_subset_left,?_⟩
    intro j t ht
    have hsub : W ∩ ⋂ i, U i ⊆ U j := inter_subset_right.trans (iInter_subset _ j)
    rcases hdec j t ht with h|h
    · exact Or.inl (hsub.trans h)
    · exact Or.inr (eq_empty_of_subset_empty ((inter_subset_inter hsub Subset.rfl).trans h.le))

#print axioms groupSections
#print axioms graph_regular
#print axioms tests


end DefinableGradient.Polar.Exclusion
