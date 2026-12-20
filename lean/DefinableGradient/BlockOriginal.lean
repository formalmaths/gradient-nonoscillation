module

public import DefinableGradient.ReturnExclusionOriginal
public import DefinableGradient.ScalarMain
public import DefinableGradient.FrameOriginal
public import DefinableGradient.PolarItineraryOriginal

/-! # The block assertion, its point case and incidence at a finite limit -/

@[expose] public section
noncomputable section
namespace DefinableGradient

/-- Theorem 2.22 (nri:block). Take the least failing
rank and the restricted rotated chart. Its canonical field simultaneously
requires access by 4.8(vi) and excludes access by 6.8. -/
theorem block_original : BlockAssertionStatement := by
  apply BlockRanks.block_of_no_chart start_original rank_reduction_original
  intro C
  obtain ⟨D⟩ := C.data NormalChart.width_origin
  let L := Polar.canonicalField D
  exact Polar.no_field_of_order_and_exclusion Polar.order_original
    Polar.Exclusion.exclusion_original D L

/-- Corollary 2.25 (cor:point-block). Apply the block bound with the
point reference and the filter of tails, then bound incidence on a tail. -/
theorem point_reference_original : PointReferenceStatement :=
  block_implies_point block_original

/-- Lemma 7.1 (lem:open-limit). Use the point reference on the
translated, reparametrized tail and transport back to the original clock. -/
theorem open_limit_original : OpenLimitStatement :=
  open_limit_of_point point_reference_original

#print axioms block_original
#print axioms point_reference_original
#print axioms open_limit_original

end DefinableGradient
