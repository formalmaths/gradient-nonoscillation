module

public import DefinableGradient.Levels
public import DefinableGradient.DiskMetricOriginal

/-! # The closure at a fixed base and energy -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Level)

/-- Lemma 3.21 (lem:level-choice, eq:fixed-level-closure), an
attainable level provides a point of the exact fiber. -/
theorem attainable {z} (hz : z ∈ C.E) :
    z.1 ∈ C.U ∧ ∃ u ∈ C.fiber z.1, C.H (z.1,u) = z.2 := by
  rwa [C.levels] at hz

/-- Lemma 3.21 (lem:level-choice), closedness, nonemptiness and
the compact first coordinate of each fixed-level closure. -/
theorem fixed_properties {z} (hz : z ∈ C.E) :
    (C.fixed z).Nonempty ∧ (∀ p ∈ C.fixed z, p.1 ∈ C.K) ∧ IsClosed (C.fixed z) := by
  obtain ⟨hy,u,hu,hH⟩ := attainable C hz
  have hu' := hu
  rw [C.fibers z.1 hy] at hu'
  rw [C.fixedLevel z hz]
  refine ⟨⟨C.data (z.1,u),subset_closure ⟨?_,u,hu,hH,rfl⟩⟩,?_,isClosed_closure⟩
  · rw [C.triple _ hu'.2]
    exact hu'.1
  · exact closure_minimal (t := Prod.fst ⁻¹' C.K) (fun _ hp ↦ hp.1)
      (C.compact.2.1.isClosed.preimage continuous_fst)

#print axioms attainable
#print axioms fixed_properties

end DefinableGradient.Levels.Choice
