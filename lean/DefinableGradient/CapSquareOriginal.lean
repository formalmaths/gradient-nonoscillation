module

public import DefinableGradient.CapSquareLoss

/-! # Comparison with a prescribed gradient -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

/-- Lemma 5.12 (lem:cap-square). Comparison with a prescribed gradient. -/
theorem square_original : SquareStatement := by
  intro D y hy s hs z hz t v w R hr hv hm Δ S hS he Y
  obtain ⟨hd,hw⟩ := Square.sizes D hy hS he
  obtain ⟨hp,hw⟩ := max_le_iff.mp hw
  have hY := (Square.velocity D hz hd).2
  have hR := Square.trial_bound D hy hv hw
  obtain ⟨hθ,hγ⟩ := Square.errors D hy hs hz hS hY hR hp
  have hu := Square.derivative D hy hs hS (hY.trans (add_le_add le_rfl hθ)) hR
  have hj := Square.twice D hy hm he
  exact ⟨hθ,hγ,hu,(Square.loss D hy hz hS hd hp hw hr hj).trans (Square.quarter D hS hθ hγ)⟩

#print axioms square_original

end DefinableGradient.Bands
