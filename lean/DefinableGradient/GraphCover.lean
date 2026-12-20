module

public import DefinableGradient.CoverWhitneyReduction
public import DefinableGradient.CoverInduction

/-! # Global finite Lipschitz graph cover -/

@[expose] public section
namespace DefinableGradient

/-- Lemma 2.37 (pre:cover), alternative proof. Two inductions on open
sets replace the input from regular cell decomposition. The final step
uses the definable Lipschitz extension of Lemma 2.35 on each projected set. -/
theorem graph_cover : GraphCoverStatement :=
  Cover.graph_cover_of_whitney fun S m hm ↦ Cover.open_whitney S m (by omega)

#print axioms graph_cover
end DefinableGradient
