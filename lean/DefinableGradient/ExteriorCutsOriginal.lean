module

public import DefinableGradient.ExteriorCutsHigh

/-! # The exterior filter and radial comparisons -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

/-- Lemma 4.3 (lem:exterior). All four assertions for the original
exterior family, including the case without any accessed width. -/
theorem exterior_original : ExteriorStatement := by
  intro C
  exact ⟨⟨Exterior.time_filter C,C.inclusion,Exterior.positive_times C,C.equality_of_empty⟩,
    fun _ h ↦ Exterior.dichotomy C h,fun _ h _ hc ↦ Exterior.scale C h hc,
    fun _ h _ hc ↦ Exterior.high C h hc⟩

#print axioms exterior_original

end DefinableGradient.Excursions
