module

public import DefinableGradient.BlockAssembly
public import DefinableGradient.PolarField
public import DefinableGradient.OpenLimit
public import DefinableGradient.WidthOrigin

/-! # Reductions of the headline results to the block argument -/

@[expose] public section
noncomputable section
namespace DefinableGradient
open NormalChart Polar

/-- Theorem 2.22 (nri:block).
The five earlier proof inputs are displayed at their original strengths,
using only part (i) of Lemma 3.6. Rotation uses the verified Lemma 2.49.
The chart and polar field used for the contradiction are constructed here. -/
theorem block_of_inputs (hs : StartStatement) (hr : RankReductionStatement)
    (hw : WidthOriginStatement) (ho : OrderStatement) (he : ExclusionStatement) :
    BlockAssertionStatement := by
  apply BlockRanks.block_of_no_chart hs hr
  intro C
  obtain ⟨D⟩ := C.data hw
  exact no_field_of_order_and_exclusion ho he D (canonicalField D)

/-- Theorem 2.22 (nri:block), discharging the rank-one step through Lemma 2.44. -/
theorem block_of_graph (hg : MinimalGraphStatement) (hr : RankReductionStatement)
    (hw : WidthOriginStatement) (ho : OrderStatement) (he : ExclusionStatement) :
    BlockAssertionStatement :=
  block_of_inputs (start_of_minimal_graph hg) hr hw ho he

/-- Theorem 2.22 (nri:block). The four inputs after applying the
origin assertion of Lemma 3.6 and reducing Corollary 2.48. -/
theorem block_of_four (hg : MinimalGraphStatement) (hr : RankReductionStatement)
    (ho : OrderStatement) (he : ExclusionStatement) : BlockAssertionStatement :=
  block_of_graph hg hr width_origin ho he

/-- Proposition 7.3 (nri:annular). Reduction to the inputs of `block_of_four`. -/
theorem annular_of_four (hg : MinimalGraphStatement) (hr : RankReductionStatement)
    (ho : OrderStatement) (he : ExclusionStatement) : AnnularIncidenceStatement :=
  annular_of_block (block_of_four hg hr ho he)

/-- Theorem 1.3 (nri:unified). Reduction to the inputs of `block_of_four`. -/
theorem ambient_of_four (hg : MinimalGraphStatement) (hr : RankReductionStatement)
    (ho : OrderStatement) (he : ExclusionStatement) : AmbientIncidenceStatement :=
  ambient_of_block (block_of_four hg hr ho he)

/-- Theorem 1.1 (thm:finite-union). Reduction to the inputs of `block_of_four`. -/
theorem euclidean_of_four (hg : MinimalGraphStatement) (hr : RankReductionStatement)
    (ho : OrderStatement) (he : ExclusionStatement) : EuclideanIncidenceStatement :=
  euclidean_of_block (block_of_four hg hr ho he)

/-- Corollary 1.2 (cor:locally-definable). Reduction to the inputs of `block_of_four`. -/
theorem local_of_four (hg : MinimalGraphStatement) (hr : RankReductionStatement)
    (ho : OrderStatement) (he : ExclusionStatement) : LocalIncidenceStatement :=
  local_of_block (block_of_four hg hr ho he)

#print axioms block_of_four
#print axioms annular_of_four
#print axioms ambient_of_four
#print axioms euclidean_of_four
#print axioms local_of_four
#print axioms block_of_inputs
#print axioms block_of_graph

end DefinableGradient
