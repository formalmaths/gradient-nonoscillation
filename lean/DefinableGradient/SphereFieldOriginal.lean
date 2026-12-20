module

public import DefinableGradient.SphereFieldChain

/-! # Comparison on the unit sphere -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Comparison

/-- Lemma 4.7 (lem:sphere-field). All six conclusions in the
source order, with the same κ and W in (iv) and (v). -/
theorem comparison_original : ComparisonStatement := by
  intro C L
  obtain ⟨κ,hκ,W,hw,hs,h₁,h₂⟩ := estimates C L
  obtain ⟨ha,ha',had,_⟩ := radius_data C L
  obtain ⟨hd,hf⟩ := potential_def C L
  obtain ⟨hc,hb⟩ := potential C L
  obtain ⟨hm,hH⟩ := metric_bounds C L
  obtain ⟨ho,_,hq⟩ := path_smooth C
  exact ⟨κ,hκ,W,hw,hs,(radius_small C L).1,(disk_open C).2,hd,hc,hb,hf,ha,ha',
    metric_smooth C L,packet_smooth C L,packet_bound C L,had,metric_def C L,packet_def C L,
    Y_def C L,Z_def C L,hm,hH,tangency C L,h₁,h₂,ho,hq,
    fun _ ht ↦ (path_values C L ht).1,
    fun _ ht ↦ ⟨(path_values C L ht).2,path_derivative C L ht⟩⟩

#print axioms comparison_original

end DefinableGradient.Polar
