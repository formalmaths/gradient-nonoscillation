module

public import DefinableGradient.PolarItineraryAccess

/-! # Order and itinerary on exterior intervals -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

/-- Theorem 4.8 (nri:polar). Order and itinerary on exterior intervals.
The itinerary and access arguments use the open set, observation and
work selected in the first four clauses. -/
theorem order_original : OrderStatement := by
  intro C L
  obtain ⟨E,hE,ho,n,q,R,α,j,l,w,W,hR,hjb,hjd,hj,hlb,hld,hl,hwb,hw,hWb,hamp,
    hW,hcost,hmono,hlim⟩ := ExteriorOrder.ordered_work C L
  have hi := Height.itinerary C hE ho hlb hld hl hR hlim hcost
  refine ⟨E,hE.1,ho,hE.2,n,q,R,α,j,l,w,W,hR,hjb,hjd,hj,hlb,hld,hl,hwb,hw,hWb,
    ?_,hmono,hW,hlim,hcost,hi,Height.access C hi⟩
  intro τ hτ
  obtain ⟨O,hO,hsub,h⟩ := hamp τ hτ
  exact ⟨O,hO.1,hsub,h⟩

#print axioms order_original

end DefinableGradient.Polar
