module

public import DefinableGradient.MainReduction
public import DefinableGradient.MetricFrame

/-! # Rank reduction and the joint main conclusion after constructing the metric frame -/

@[expose] public section
namespace DefinableGradient
open NormalChart Polar ScalarCounts

/-- Proposition 2.52 (nri:s2:blocks), reduced to Lemma 2.44 alone. -/
theorem rank_of_minimal (hmin : MinimalGraphStatement) : RankReductionStatement :=
  rank_of_graph_frame hmin metric_frame

/-- Theorem 2.22 (nri:block), with the frame supplied by Lemma 2.46. -/
theorem block_without_frame (hcov : GraphCoverStatement) (hsg : SignGraphsStatement)
    (ho : OrderStatement) (he : ExclusionStatement) : BlockAssertionStatement :=
  block_of_five hcov hsg metric_frame ho he

/-- Proposition 7.3 (nri:annular), Theorem 1.3 (nri:unified),
Theorem 1.1 (thm:finite-union) and Corollary 1.2 (cor:locally-definable).
The four remaining inputs concern graph covers, sign graphs, order and exclusion. -/
theorem main_without_frame (hcov : GraphCoverStatement) (hsg : SignGraphsStatement)
    (ho : OrderStatement) (he : ExclusionStatement) :
    AnnularIncidenceStatement ∧ AmbientIncidenceStatement ∧
      EuclideanIncidenceStatement ∧ LocalIncidenceStatement :=
  main_of_five hcov hsg metric_frame ho he

#print axioms rank_of_minimal
#print axioms block_without_frame
#print axioms main_without_frame
end DefinableGradient
