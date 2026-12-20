module

public import DefinableGradient.FrameReduction
public import DefinableGradient.GraphCoverOriginal

/-! # Joint reduction with the global graph cover and metric frame supplied -/

@[expose] public section
namespace DefinableGradient
open NormalChart Polar ScalarCounts

/-- Lemma 2.44 (lem:minimal-graph), conditional on the sign decomposition of 2.39. -/
theorem minimal_of_sign_graphs (hsg : SignGraphsStatement) : MinimalGraphStatement :=
  minimal_of_graphs graph_cover_original hsg

/-- Corollary 2.48 (cor:start), conditional on the sign decomposition of 2.39. -/
theorem start_of_sign_graphs (hsg : SignGraphsStatement) : StartStatement :=
  start_of_graphs graph_cover_original hsg

/-- Proposition 2.52 (nri:s2:blocks), conditional on the sign decomposition of 2.39. -/
theorem rank_of_sign_graphs (hsg : SignGraphsStatement) : RankReductionStatement :=
  rank_of_minimal (minimal_of_sign_graphs hsg)

/-- Theorem 2.22 (nri:block), with Lemmas 2.37 and 2.46 supplied. -/
theorem block_without_graph_cover (hsg : SignGraphsStatement)
    (ho : OrderStatement) (he : ExclusionStatement) : BlockAssertionStatement :=
  block_without_frame graph_cover_original hsg ho he

/-- Proposition 7.3 (nri:annular), Theorem 1.3 (nri:unified),
Theorem 1.1 (thm:finite-union) and Corollary 1.2 (cor:locally-definable).
The remaining inputs are the sign decomposition, order and exclusion. -/
theorem main_without_graph_cover (hsg : SignGraphsStatement)
    (ho : OrderStatement) (he : ExclusionStatement) :
    AnnularIncidenceStatement ∧ AmbientIncidenceStatement ∧
      EuclideanIncidenceStatement ∧ LocalIncidenceStatement :=
  main_without_frame graph_cover_original hsg ho he

#print axioms minimal_of_sign_graphs
#print axioms start_of_sign_graphs
#print axioms rank_of_sign_graphs
#print axioms block_without_graph_cover
#print axioms main_without_graph_cover
end DefinableGradient
