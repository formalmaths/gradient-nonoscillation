module

public import DefinableGradient.ScalarCrossingOriginal
public import DefinableGradient.ScalarMinimalOriginal
public import DefinableGradient.LowerDimensionOriginal
public import DefinableGradient.ChartTransferOriginal
public import DefinableGradient.RankSource
public import DefinableGradient.CoverMain
import DefinableGradient.FrameOriginal

/-! # From scalar alternation to the two polar inputs -/

@[expose] public section
namespace DefinableGradient

/-- Lemma 2.44 (lem:minimal-graph). Apply the signed quotient proof with
the lower-graph, finite-cover and scalar-crossing results. -/
theorem minimal_graph_original : MinimalGraphStatement :=
  minimal_graph_from_original_steps graph_lower_original graph_cover_original
    ScalarCounts.scalar_crossing_original

/-- Corollary 2.48 (cor:start). Maximality and the incompatible rank
inequalities in Lemma 2.44 exclude unbounded alternation at rank one. -/
theorem start_original : StartStatement :=
  start_of_minimal_graph minimal_graph_original

/-- Proposition 2.52 (nri:s2:blocks). Apply the exact-rank argument, the
frame and transfer lemmas, and restrict all five failure clauses to the
open set of visits. -/
theorem rank_reduction_original : RankReductionStatement :=
  rank_of_original_steps minimal_graph_original NormalChart.metric_frame_original
    NormalChart.chart_transfer_original

/-- Theorem 2.22 (nri:block). The original least-rank contradiction with
the two propositions about the constructed polar field as its inputs. -/
theorem block_of_polar (ho : Polar.OrderStatement) (he : Polar.ExclusionStatement) :
    BlockAssertionStatement :=
  block_of_inputs start_original rank_reduction_original NormalChart.width_origin ho he

/-- Proposition 7.3 (nri:annular), Theorem 1.3 (nri:unified), Theorem
1.1 (thm:finite-union) and Corollary 1.2 (cor:locally-definable).
The two inputs are the order and exclusion statements on the polar field. -/
theorem main_of_polar (ho : Polar.OrderStatement) (he : Polar.ExclusionStatement) :
    AnnularIncidenceStatement ∧ AmbientIncidenceStatement ∧
      EuclideanIncidenceStatement ∧ LocalIncidenceStatement := by
  have block := block_of_polar ho he
  exact ⟨annular_of_block block, ambient_of_block block,
    euclidean_of_block block, local_of_block block⟩

#print axioms minimal_graph_original
#print axioms start_original
#print axioms rank_reduction_original
#print axioms block_of_polar
#print axioms main_of_polar
end DefinableGradient
