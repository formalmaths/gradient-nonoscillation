module

public import DefinableGradient.CapSeparateTests
public import DefinableGradient.CapSeparateContact

/-! # Separation of two energy positions -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

/-- Lemma 5.19 (nri:separator, eq:cap-order).
Separation of two energy positions. -/
theorem separation_original : SeparationStatement := by
  intro D y hy r hr lam hl z hz h₀ h₁ hu hreg
  apply eq_empty_of_forall_notMem
  rintro p ⟨hp,hi,horder⟩
  obtain ⟨hm,hp',hd⟩ := Separation.sign_sets D hy
  obtain ⟨i,hI,hL,hR,hs,hatt⟩ :=
    Separation.choose D detection_original hy hr hl hz h₀ h₁ hu hreg hp hi horder hm hp' hd
  exact Separation.impossible D hy hp hi horder hI hL hR hs hatt

#print SeparationStatement
#check @separation_original
#print axioms separation_original

end DefinableGradient.Bands
