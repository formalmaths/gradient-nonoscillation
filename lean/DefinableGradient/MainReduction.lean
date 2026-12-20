module

public import DefinableGradient.RankAssembly
public import DefinableGradient.ChartTransfer

/-! # The remaining implications after inversion and normal transfer -/

@[expose] public section
namespace DefinableGradient
open NormalChart Polar ScalarCounts

/-- Proposition 2.52 (nri:s2:blocks), reduction with explicit graph and frame inputs. -/
theorem rank_of_graph_frame (hmin : MinimalGraphStatement) (hframe : FrameStatement) :
    RankReductionStatement :=
  rank_of_graph_frame_transfer hmin hframe chart_transfer

/-- Theorem 2.22 (nri:block), conditional on five earlier statements. -/
theorem block_of_five (hcov : GraphCoverStatement) (hsg : SignGraphsStatement)
    (hf : FrameStatement) (ho : OrderStatement) (he : ExclusionStatement) :
    BlockAssertionStatement :=
  block_of_geometric_inputs hcov hsg hf chart_transfer ho he

/-- Proposition 7.3 (nri:annular), Theorem 1.3 (nri:unified),
Theorem 1.1 (thm:finite-union) and Corollary 1.2 (cor:locally-definable).
This is a conditional proof of the conjunction. -/
theorem main_of_five (hcov : GraphCoverStatement) (hsg : SignGraphsStatement)
    (hf : FrameStatement) (ho : OrderStatement) (he : ExclusionStatement) :
    AnnularIncidenceStatement ∧ AmbientIncidenceStatement ∧
      EuclideanIncidenceStatement ∧ LocalIncidenceStatement :=
  main_of_geometric_inputs hcov hsg hf chart_transfer ho he

#print axioms rank_of_graph_frame
#print axioms block_of_five
#print axioms main_of_five
end DefinableGradient
