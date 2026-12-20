module

public import DefinableGradient.ComparisonStable

/-! # Lemma 4.12, derivative of the comparison rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

/-- Lemma 4.12 (nri:rows). Retain exactly the part of G where the width
is smaller than the base radius and use both estimates there. -/
theorem rows_original : RowsStatement := by
  intro C Λ hΛ hm σ τ hf G hG ho hsu E hc hdet L hL hj hcov
  obtain ⟨hg,hgo⟩ := Comparison.narrow C hG ho
  refine ⟨_,hg,hgo,fun _ h ↦ h.1,?_⟩
  intro y hy hb v z j hz
  exact Comparison.stable C hΛ hm σ (fun x hx i l ↦ (hf x hx i l j).1)
    τ (fun x hx k ↦ (hf x hx ⟨0,(dim C.m C.k).pos⟩ ⟨0,C.positiveDim⟩ k).2)
    hG ho hc hdet hL hj hcov hsu hy hb.1 hb.2 v z j hz

#check @rows_original
#print axioms rows_original

end DefinableGradient.Lift
