module

public import DefinableGradient.CapPassContact

/-! # One-sided contact at a band endpoint -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

/-- Lemma 5.15 (nri:cap:end). One-sided contact at a band endpoint. -/
theorem passage_original : PassageStatement := by
  intro D y hy r hr hc Δ Q
  have h := Passage.alternatives D hy hr hc
  refine ⟨h,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro ⟨a,b⟩ ⟨hp,hi,hs⟩
  exact Passage.impossible D hr h hp.2.2 hi hs

#print axioms passage_original

end DefinableGradient.Bands
