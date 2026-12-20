module

public import DefinableGradient.PolarTestGradient

/-! # Persistence of polar tests -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

/-- Lemma 4.4 (lem:polar-type), parts (i)–(iii) in manuscript order. -/
theorem polar_tests_original : PolarTestsStatement := by
  intro C
  exact ⟨PolarTests.complete C,fun _ hR _ he ↦ PolarTests.uniform_test C hR he,
    fun _ ha ho _ hb hd hc ↦ PolarTests.gradient_small C ha ho hb hd hc⟩

#print axioms polar_tests_original

end DefinableGradient.Excursions
