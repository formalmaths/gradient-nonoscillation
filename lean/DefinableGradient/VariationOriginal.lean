module

public import DefinableGradient.VariationGlobal
public import DefinableGradient.RestrictedField

/-! # Corollary 8.5 on variation and global incidence -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations
open Blocks Annular

/-- Corollary 8.5 (nri:variation). Parts (i)–(ii) use the endwise
sign partition. Part (iii) follows from local and terminal incidence.
For (iv), extend the clock rate by zero off J, apply Lemma 8.4 to
the definable field on Ω, and use the finite time partition from (iii). -/
theorem variation_original : VariationStatement := by
  classical
  intro C q Ω hs hd f hf E g
  obtain ⟨hsign, hvar⟩ := variation_end clocks_original C q Ω hs hd f hf
  refine ⟨hsign, hvar, fun _ ht _ ha hA hm hl ↦ global_incidence C ht ha hA hm hl, ?_⟩
  intro s ht he hb hm hl
  let ρ := fun t ↦ if t ∈ interior C.I then C.rate t else 0
  have hr : ∀ t ∈ C.I, 0 ≤ ρ t := by
    intro t _
    unfold ρ
    split
    · exact C.hrate.1 t ‹_›
    · exact le_rfl
  have hflow : ∀ᵐ t : ℝ, t ∈ interior C.I → t ∈ E →
      HasDerivAt C.θ (ρ t • C.X (C.θ t)) t := by
    filter_upwards [C.flow] with t ht
    intro h _
    simpa only [ρ, ite_eq_left h] using ht h
  have hX : C.S.DefMap C.U C.X := metric_field_def (d := C.n) (M := C.M)
    Subset.rfl C.hU.1 C.hF.1 C.hF.2 C.hM.2 hm (fun w hw ↦ (C.fields.2.2 w hw).1)
  have hx := C.S.defMap_subset C.n.pos C.n.pos hX hd hs
  obtain ⟨B, hp, hB, hdef, _, hest⟩ := observation_pieces_original C.S C.n q Ω hd f C.X hf hx
    C.I C.hI.1 C.hI.2 C.θ C.hθ.2 ρ hr hflow
  obtain ⟨P, hfin, hpart, hcell⟩ := time_partition C ht hm hl hp hB hdef
  obtain ⟨hsH, hcv⟩ := sides_convex C ht
  have h := hest (sides C s) he hcv P hpart ⟨s, hsH⟩
    (fun K hk ↦ ⟨(hpart.1 K hk).1.trans he, (hcell K hk).1⟩)
    hfin hb (fun K hk ↦ (hcell K hk).2)
  exact h.trans_lt (EReal.coe_lt_top _)

#check @variation_original
#print axioms variation_original

end Observations

end DefinableGradient
