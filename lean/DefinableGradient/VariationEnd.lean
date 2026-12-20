module

public import DefinableGradient.VariationEndSigns
public import DefinableGradient.VariationEndBounds

/-! # Corollary 8.5 (nri:variation), the two conclusions on oriented ends -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations
open Formula OMinimal Minimum Blocks

/-- Corollary 8.5(i)–(ii) (nri:variation, it:signs and it:bounded).
From Corollary 8.2, choose one tail on which all signed coordinates are
monotone. Under the boundedness hypothesis, use that same tail for the
finite variation estimate and convergence in eq:obs-bounded. -/
theorem variation_end (hclock : ClocksStatement) (C : Clock) (q : ℕ+)
    (Ω : Set (Point C.n)) (hs : Ω ⊆ C.U) (hd : C.S.DefSet Ω)
    (f : Point C.n → Point q) (hf : C.S.DefMap Ω f) :
    (∀ z ∈ C.Z, ∀ a ∈ oriented C.I z,
      let O := oriented C.I z
      let x := turn C.θ z
      O ∩ Ioi a ⊆ O ∩ x ⁻¹' Ω →
        ∃ b ∈ O ∩ Ioi a, SignedMonotone (f ∘ x) (O ∩ Ioi b)) ∧
    (∀ z ∈ C.Z, ∀ a ∈ oriented C.I z,
      let O := oriented C.I z
      let x := turn C.θ z
      O ∩ Ioi a ⊆ O ∩ x ⁻¹' Ω →
      BddAbove ((fun t ↦ ‖f (x t)‖) '' (O ∩ Ioi a)) →
        ∃ b ∈ O ∩ Ioi a, ∃ w : Point q, totalVariation (O ∩ Ioi b) (f ∘ x) < ⊤ ∧
          EndZero O (fun r ↦ ‖f (x r) - w‖)) := by
  constructor
  · intro z hz a ha O x hΩ
    exact variation_signs C hclock hs hd hf hz ha hΩ
  · intro z hz a ha O x hΩ hbdd
    obtain ⟨b,hb,hsign⟩ := variation_signs C hclock hs hd hf hz ha hΩ
    have ho : IsOpen O := by
      unfold O
      rw [C.oriented_eq hz]
      exact isOpen_interior.preimage (continuous_const.mul continuous_id)
    have hu (r) (hr : r ∈ O ∩ Ioi b) : ‖(f ∘ x) r‖ ≤ peak (f ∘ x) (O ∩ Ioi a) := by
      apply le_csSup hbdd
      exact ⟨r,⟨hr.1,lt_trans hb.2 hr.2⟩,rfl⟩
    obtain ⟨w,hw⟩ := variation_limit ho hb.1 hu hsign
    have hv := variation_bound_end (C.oriented_convex hz) hb.2 hb.1 hbdd hsign
    exact ⟨b,hb,w,hv.trans_lt (EReal.coe_lt_top _),hw⟩

#print axioms variation_end

end DefinableGradient.Observations
