module

public import DefinableGradient.CapDetectEstimate

/-! # Detection of a regular exit -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Detection

/-- Lemma 5.18 (nri:detect, eq:cap-detect). Detection of a regular exit. -/
theorem detection_original : DetectionStatement := by
  intro D y hy s hs j he hr hreg d
  obtain ⟨hd,_,_,hp,_,_⟩ := theta_sign D hy hs he hr hreg
  exact ⟨hd,hs,_,(witness_size D hy he hr).2.2,hp,residual_strict D hy hs he hr hreg⟩

#print DetectionStatement
#check @detection_original
#print axioms detection_original

end DefinableGradient.Bands
