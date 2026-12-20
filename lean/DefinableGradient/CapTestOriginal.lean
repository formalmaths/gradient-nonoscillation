module

public import DefinableGradient.CapTestCommon
public import DefinableGradient.CapTestPath

/-! # Simultaneous decisions and derivatives along the trajectory -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

/-- Lemma 5.10 (lem:cap-tests). Simultaneous decisions and both
derivative identities on the whole time preimage of O. -/
theorem decisions_original : DecisionsStatement := by
  intro B
  exact ⟨Decision.common B,fun _ hg _ ht ↦ Decision.path_rates B hg ht⟩

#print axioms decisions_original

end DefinableGradient.Bands
