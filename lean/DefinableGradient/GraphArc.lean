module

public import DefinableGradient.ArcVariation
public import DefinableGradient.ArcCoords
public import DefinableGradient.ArcDef
public import DefinableGradient.ArcDense

/-! # Variation along a definable arc, an alternative proof -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient

/-- Lemma 2.36 (lem:graph-arc). Alternative proof from the o-minimal
axioms, via finiteness of the exceptional set and comparison of slopes. -/
theorem graph_arc : GraphArcStatement := by
  intro S m A hA α g I hc hg hα hfg hlen hd
  have he := Arc.finite_bad S m α g hc hg hα hfg Arc.dense_diff (Arc.bad_def S)
  exact Arc.variation_bound hc hg hlen.ne hA he hd

#print axioms graph_arc

end DefinableGradient
