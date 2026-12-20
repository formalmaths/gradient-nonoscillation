module

public import DefinableGradient.WorkPrimitiveStrip

/-! # Primitives on a moving energy interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels
open Matrix OMinimal Formula Minimum

/-- Lemma 3.29 (lem:work-primitive), primitives on a moving energy interval.
All five clauses with the original common restriction and the given D. -/
theorem work_primitive_original : WorkPrimitiveStatement := by
  intro S m M hM U T hT V hv ho f hf D hD
  have hc := WorkPrimitive.continuous hM hf hD
  have hi := WorkPrimitive.increments hf hD
  obtain ⟨W,hw,hw',hs,p,L,hL,j,hj,hb,hd,hpay⟩ := WorkPrimitive.payment hM hT hv ho hf
  obtain ⟨d,hm,hdc,hr,hu,h⟩ := WorkPrimitive.limit hM hT hv ho hf hD
  exact ⟨W,hw,hw',hs,p,L,hL,j,hj,hb,hd,d,hm,hdc,hr,hc,hi,hu,hpay,
    WorkPrimitive.strip hM hT hw hs hf hD h⟩

#print axioms work_primitive_original

end DefinableGradient.Levels
