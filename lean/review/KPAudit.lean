import DefinableGradient
set_option pp.maxSteps 10000000
set_option pp.deepTerms true
set_option pp.proofs true

#print DefinableGradient.GraphCoverStatement
#print DefinableGradient.GraphArcStatement
#print DefinableGradient.KP.before
#print DefinableGradient.KP.FullArc
#print DefinableGradient.KP.region
#print DefinableGradient.KP.Height
#print DefinableGradient.KP.Band
#print DefinableGradient.KP.Standard
#print DefinableGradient.KP.LRegular
#print DefinableGradient.KP.QuasiConvex
#print DefinableGradient.KP.Lemma11
#print DefinableGradient.KP.Embedded
#print DefinableGradient.KP.Stratifies
#print DefinableGradient.KP.fiber
#print DefinableGradient.KP.Proposition14
#print DefinableGradient.KP.Exact
#print DefinableGradient.KP.Piece
#print DefinableGradient.KP.sheet
#print DefinableGradient.KP.controlled
#check @DefinableGradient.KP.tight_pieces
#print axioms DefinableGradient.KP.tight_pieces
#check @DefinableGradient.graph_cover_original
#print axioms DefinableGradient.graph_cover_original
#check @DefinableGradient.KP.Standard.arcs
#print axioms DefinableGradient.KP.Standard.arcs
#check @DefinableGradient.KP.graph_pieces
#print axioms DefinableGradient.KP.graph_pieces
#check @DefinableGradient.KP.FullArc.graphK
#print axioms DefinableGradient.KP.FullArc.graphK
#check @DefinableGradient.KP.application
#print axioms DefinableGradient.KP.application
#check @DefinableGradient.KP.before
#print axioms DefinableGradient.KP.before
#check @DefinableGradient.KP.FullArc
#print axioms DefinableGradient.KP.FullArc
#check @DefinableGradient.KP.FullArc.short
#print axioms DefinableGradient.KP.FullArc.short
#check @DefinableGradient.KP.before_append
#print axioms DefinableGradient.KP.before_append
#check @DefinableGradient.KP.FullArc.inherit
#print axioms DefinableGradient.KP.FullArc.inherit
#check @DefinableGradient.KP.Standard.graph_arc
#print axioms DefinableGradient.KP.Standard.graph_arc
#check @DefinableGradient.KP.axes_near
#print axioms DefinableGradient.KP.axes_near
#check @DefinableGradient.KP.axes_isometries
#print axioms DefinableGradient.KP.axes_isometries
#check @DefinableGradient.KP.axes_bound
#print axioms DefinableGradient.KP.axes_bound
#check @DefinableGradient.KP.region
#print axioms DefinableGradient.KP.region
#check @DefinableGradient.KP.mem_region
#print axioms DefinableGradient.KP.mem_region
#check @DefinableGradient.KP.Band.base_def
#print axioms DefinableGradient.KP.Band.base_def
#check @DefinableGradient.KP.lower_def
#print axioms DefinableGradient.KP.lower_def
#check @DefinableGradient.KP.upper_def
#print axioms DefinableGradient.KP.upper_def
#check @DefinableGradient.KP.proposition14_zero
#print axioms DefinableGradient.KP.proposition14_zero
#check @DefinableGradient.KP.Height
#print axioms DefinableGradient.KP.Height
#check @DefinableGradient.KP.Band
#print axioms DefinableGradient.KP.Band
#check @DefinableGradient.KP.Standard
#print axioms DefinableGradient.KP.Standard
#check @DefinableGradient.KP.LRegular
#print axioms DefinableGradient.KP.LRegular
#check @DefinableGradient.KP.QuasiConvex
#print axioms DefinableGradient.KP.QuasiConvex
#check @DefinableGradient.KP.Lemma11
#print axioms DefinableGradient.KP.Lemma11
#check @DefinableGradient.KP.Embedded
#print axioms DefinableGradient.KP.Embedded
#check @DefinableGradient.KP.Stratifies
#print axioms DefinableGradient.KP.Stratifies
#check @DefinableGradient.KP.fiber
#print axioms DefinableGradient.KP.fiber
#check @DefinableGradient.KP.Proposition14
#print axioms DefinableGradient.KP.Proposition14
#check @DefinableGradient.KP.clamp_graph
#print axioms DefinableGradient.KP.clamp_graph
#check @DefinableGradient.KP.clamp_max
#print axioms DefinableGradient.KP.clamp_max
#check @DefinableGradient.KP.clamp_min
#print axioms DefinableGradient.KP.clamp_min
#check @DefinableGradient.KP.clamp_full
#print axioms DefinableGradient.KP.clamp_full
#check @DefinableGradient.KP.clamp_above
#print axioms DefinableGradient.KP.clamp_above
#check @DefinableGradient.KP.clamp_below
#print axioms DefinableGradient.KP.clamp_below
#check @DefinableGradient.KP.clamp_between
#print axioms DefinableGradient.KP.clamp_between
#check @DefinableGradient.KP.coincide
#print axioms DefinableGradient.KP.coincide
#check @DefinableGradient.KP.base_dense
#print axioms DefinableGradient.KP.base_dense
#check @DefinableGradient.KP.sheet_height
#print axioms DefinableGradient.KP.sheet_height
#check @DefinableGradient.KP.lift_controlled
#print axioms DefinableGradient.KP.lift_controlled
#check @DefinableGradient.KP.Exact
#print axioms DefinableGradient.KP.Exact
#check @DefinableGradient.KP.union_def
#print axioms DefinableGradient.KP.union_def
#check @DefinableGradient.KP.standard_point
#print axioms DefinableGradient.KP.standard_point
#check @DefinableGradient.KP.exact_finite
#print axioms DefinableGradient.KP.exact_finite
#check @DefinableGradient.KP.Piece
#print axioms DefinableGradient.KP.Piece
#check @DefinableGradient.KP.Height.enlarge
#print axioms DefinableGradient.KP.Height.enlarge
#check @DefinableGradient.KP.Band.enlarge
#print axioms DefinableGradient.KP.Band.enlarge
#check @DefinableGradient.KP.Standard.enlarge
#print axioms DefinableGradient.KP.Standard.enlarge
#check @DefinableGradient.KP.Height.prefix
#print axioms DefinableGradient.KP.Height.prefix
#check @DefinableGradient.KP.Standard.stack
#print axioms DefinableGradient.KP.Standard.stack
#check @DefinableGradient.KP.drop_of_no_patch
#print axioms DefinableGradient.KP.drop_of_no_patch
#check @DefinableGradient.KP.induction_exact
#print axioms DefinableGradient.KP.induction_exact
#check @DefinableGradient.KP.optional_height
#print axioms DefinableGradient.KP.optional_height
#check @DefinableGradient.KP.dense_open_band
#print axioms DefinableGradient.KP.dense_open_band
#check @DefinableGradient.KP.dense_piece_rotate
#print axioms DefinableGradient.KP.dense_piece_rotate
#check @DefinableGradient.KP.interior_dense
#print axioms DefinableGradient.KP.interior_dense
#check @DefinableGradient.KP.Piece.rotate
#print axioms DefinableGradient.KP.Piece.rotate
#check @DefinableGradient.KP.interval_band
#print axioms DefinableGradient.KP.interval_band
#check @DefinableGradient.KP.rotate_band_eq
#print axioms DefinableGradient.KP.rotate_band_eq
#check @DefinableGradient.KP.Piece.band_lift
#print axioms DefinableGradient.KP.Piece.band_lift
#check @DefinableGradient.KP.Height.of_open_local
#print axioms DefinableGradient.KP.Height.of_open_local
#check @DefinableGradient.KP.Height.restrict
#print axioms DefinableGradient.KP.Height.restrict
#check @DefinableGradient.KP.Height.rotate
#print axioms DefinableGradient.KP.Height.rotate
#check @DefinableGradient.KP.height_lipschitz
#print axioms DefinableGradient.KP.height_lipschitz
#check @DefinableGradient.KP.lift_norm_sq
#print axioms DefinableGradient.KP.lift_norm_sq
#check @DefinableGradient.KP.lift_constant
#print axioms DefinableGradient.KP.lift_constant
#check @DefinableGradient.KP.lift_lipschitz
#print axioms DefinableGradient.KP.lift_lipschitz
#check @DefinableGradient.KP.length_of_lipschitz
#print axioms DefinableGradient.KP.length_of_lipschitz
#check @DefinableGradient.KP.block_axes
#print axioms DefinableGradient.KP.block_axes
#check @DefinableGradient.KP.Piece.section
#print axioms DefinableGradient.KP.Piece.section
#check @DefinableGradient.KP.line_interval_band
#print axioms DefinableGradient.KP.line_interval_band
#check @DefinableGradient.KP.interval_piece
#print axioms DefinableGradient.KP.interval_piece
#check @DefinableGradient.KP.line_dense
#print axioms DefinableGradient.KP.line_dense
#check @DefinableGradient.KP.meet_sections
#print axioms DefinableGradient.KP.meet_sections
#check @DefinableGradient.KP.remove_patches
#print axioms DefinableGradient.KP.remove_patches
#check @DefinableGradient.KP.proposition14_needed
#print axioms DefinableGradient.KP.proposition14_needed
#check @DefinableGradient.KP.patch_bound
#print axioms DefinableGradient.KP.patch_bound
#check @DefinableGradient.KP.append_def
#print axioms DefinableGradient.KP.append_def
#check @DefinableGradient.KP.height_def
#print axioms DefinableGradient.KP.height_def
#check @DefinableGradient.KP.slope
#print axioms DefinableGradient.KP.slope
#check @DefinableGradient.KP.Band.lift
#print axioms DefinableGradient.KP.Band.lift
#check @DefinableGradient.KP.interval_def
#print axioms DefinableGradient.KP.interval_def
#check @DefinableGradient.KP.Standard.path
#print axioms DefinableGradient.KP.Standard.path
#check @DefinableGradient.KP.Standard.whitney
#print axioms DefinableGradient.KP.Standard.whitney
#check @DefinableGradient.KP.mem_cylinder_union
#print axioms DefinableGradient.KP.mem_cylinder_union
#check @DefinableGradient.KP.singleton_no_cylinders
#print axioms DefinableGradient.KP.singleton_no_cylinders
#check @DefinableGradient.KP.rotated_singleton_no_cylinders
#print axioms DefinableGradient.KP.rotated_singleton_no_cylinders
#check @DefinableGradient.KP.singleton_cell
#print axioms DefinableGradient.KP.singleton_cell
#check @DefinableGradient.KP.forced_piece
#print axioms DefinableGradient.KP.forced_piece
#check @DefinableGradient.KP.sheet
#print axioms DefinableGradient.KP.sheet
#check @DefinableGradient.KP.controlled
#print axioms DefinableGradient.KP.controlled
#check @DefinableGradient.KP.sheet_def
#print axioms DefinableGradient.KP.sheet_def
#check @DefinableGradient.KP.controlled_def
#print axioms DefinableGradient.KP.controlled_def
#check @DefinableGradient.KP.sheet_image
#print axioms DefinableGradient.KP.sheet_image
#check @DefinableGradient.KP.select_exact
#print axioms DefinableGradient.KP.select_exact
#check @DefinableGradient.KP.dimension_insert_zero
#print axioms DefinableGradient.KP.dimension_insert_zero
#check @DefinableGradient.KP.Band.patch
#print axioms DefinableGradient.KP.Band.patch
#check @DefinableGradient.KP.Standard.patch
#print axioms DefinableGradient.KP.Standard.patch
#check @DefinableGradient.KP.fiber_zero
#print axioms DefinableGradient.KP.fiber_zero
#check @DefinableGradient.KP.select_cells
#print axioms DefinableGradient.KP.select_cells
#check @DefinableGradient.KP.thin_sheets
#print axioms DefinableGradient.KP.thin_sheets
#check @DefinableGradient.KP.axis_sheets
#print axioms DefinableGradient.KP.axis_sheets
#check @DefinableGradient.KP.sheets
#print axioms DefinableGradient.KP.sheets
#check @DefinableGradient.KP.hasFDerivWithinAt_of_eqOn_tangentCone
#print axioms DefinableGradient.KP.hasFDerivWithinAt_of_eqOn_tangentCone
#check @DefinableGradient.KP.height_iff_tangent
#print axioms DefinableGradient.KP.height_iff_tangent
open DefinableGradient
#check (graph_cover_original : ∀ (S : OMinimal) (n : ℕ+) (j : ℕ) (E : Set (Point n)),
  S.DefSet E → dimension E ≤ (j : EReal) → j < n.val →
  ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n) (h : Fin p → Point j → Point (n.val - j)),
    (∀ i, S.DefMap Set.univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
    ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u))
#print KP.proposition14_needed
#print KP.tight_pieces
#print graph_cover_original
#print main_without_graph_cover
example : DefinableGradient.KP.Proposition14 → DefinableGradient.GraphCoverStatement :=
  DefinableGradient.KP.application
example : DefinableGradient.GraphCoverStatement := DefinableGradient.graph_cover_original
example {n : ℕ} {S : DefinableGradient.OMinimal} {E : Set (DefinableGradient.Point n)}
    (h : S.DefSet E) (hi : interior E = ∅) : DefinableGradient.KP.Exact S E :=
  DefinableGradient.KP.proposition14_needed h hi
set_option pp.all true
#check @DefinableGradient.KP.tight_pieces
#check @DefinableGradient.graph_cover_original
#check @DefinableGradient.KP.Standard.arcs
#check @DefinableGradient.KP.graph_pieces
#check @DefinableGradient.KP.FullArc.graphK
#check @DefinableGradient.KP.application
#check @DefinableGradient.KP.before
#check @DefinableGradient.KP.FullArc
#check @DefinableGradient.KP.FullArc.short
#check @DefinableGradient.KP.before_append
#check @DefinableGradient.KP.FullArc.inherit
#check @DefinableGradient.KP.Standard.graph_arc
#check @DefinableGradient.KP.axes_near
#check @DefinableGradient.KP.axes_isometries
#check @DefinableGradient.KP.axes_bound
#check @DefinableGradient.KP.region
#check @DefinableGradient.KP.mem_region
#check @DefinableGradient.KP.Band.base_def
#check @DefinableGradient.KP.lower_def
#check @DefinableGradient.KP.upper_def
#check @DefinableGradient.KP.proposition14_zero
#check @DefinableGradient.KP.Height
#check @DefinableGradient.KP.Band
#check @DefinableGradient.KP.Standard
#check @DefinableGradient.KP.LRegular
#check @DefinableGradient.KP.QuasiConvex
#check @DefinableGradient.KP.Lemma11
#check @DefinableGradient.KP.Embedded
#check @DefinableGradient.KP.Stratifies
#check @DefinableGradient.KP.fiber
#check @DefinableGradient.KP.Proposition14
#check @DefinableGradient.KP.clamp_graph
#check @DefinableGradient.KP.clamp_max
#check @DefinableGradient.KP.clamp_min
#check @DefinableGradient.KP.clamp_full
#check @DefinableGradient.KP.clamp_above
#check @DefinableGradient.KP.clamp_below
#check @DefinableGradient.KP.clamp_between
#check @DefinableGradient.KP.coincide
#check @DefinableGradient.KP.base_dense
#check @DefinableGradient.KP.sheet_height
#check @DefinableGradient.KP.lift_controlled
#check @DefinableGradient.KP.Exact
#check @DefinableGradient.KP.union_def
#check @DefinableGradient.KP.standard_point
#check @DefinableGradient.KP.exact_finite
#check @DefinableGradient.KP.Piece
#check @DefinableGradient.KP.Height.enlarge
#check @DefinableGradient.KP.Band.enlarge
#check @DefinableGradient.KP.Standard.enlarge
#check @DefinableGradient.KP.Height.prefix
#check @DefinableGradient.KP.Standard.stack
#check @DefinableGradient.KP.drop_of_no_patch
#check @DefinableGradient.KP.induction_exact
#check @DefinableGradient.KP.optional_height
#check @DefinableGradient.KP.dense_open_band
#check @DefinableGradient.KP.dense_piece_rotate
#check @DefinableGradient.KP.interior_dense
#check @DefinableGradient.KP.Piece.rotate
#check @DefinableGradient.KP.interval_band
#check @DefinableGradient.KP.rotate_band_eq
#check @DefinableGradient.KP.Piece.band_lift
#check @DefinableGradient.KP.Height.of_open_local
#check @DefinableGradient.KP.Height.restrict
#check @DefinableGradient.KP.Height.rotate
#check @DefinableGradient.KP.height_lipschitz
#check @DefinableGradient.KP.lift_norm_sq
#check @DefinableGradient.KP.lift_constant
#check @DefinableGradient.KP.lift_lipschitz
#check @DefinableGradient.KP.length_of_lipschitz
#check @DefinableGradient.KP.block_axes
#check @DefinableGradient.KP.Piece.section
#check @DefinableGradient.KP.line_interval_band
#check @DefinableGradient.KP.interval_piece
#check @DefinableGradient.KP.line_dense
#check @DefinableGradient.KP.meet_sections
#check @DefinableGradient.KP.remove_patches
#check @DefinableGradient.KP.proposition14_needed
#check @DefinableGradient.KP.patch_bound
#check @DefinableGradient.KP.append_def
#check @DefinableGradient.KP.height_def
#check @DefinableGradient.KP.slope
#check @DefinableGradient.KP.Band.lift
#check @DefinableGradient.KP.interval_def
#check @DefinableGradient.KP.Standard.path
#check @DefinableGradient.KP.Standard.whitney
#check @DefinableGradient.KP.mem_cylinder_union
#check @DefinableGradient.KP.singleton_no_cylinders
#check @DefinableGradient.KP.rotated_singleton_no_cylinders
#check @DefinableGradient.KP.singleton_cell
#check @DefinableGradient.KP.forced_piece
#check @DefinableGradient.KP.sheet
#check @DefinableGradient.KP.controlled
#check @DefinableGradient.KP.sheet_def
#check @DefinableGradient.KP.controlled_def
#check @DefinableGradient.KP.sheet_image
#check @DefinableGradient.KP.select_exact
#check @DefinableGradient.KP.dimension_insert_zero
#check @DefinableGradient.KP.Band.patch
#check @DefinableGradient.KP.Standard.patch
#check @DefinableGradient.KP.fiber_zero
#check @DefinableGradient.KP.select_cells
#check @DefinableGradient.KP.thin_sheets
#check @DefinableGradient.KP.axis_sheets
#check @DefinableGradient.KP.sheets
#check @DefinableGradient.KP.hasFDerivWithinAt_of_eqOn_tangentCone
#check @DefinableGradient.KP.height_iff_tangent
#print DefinableGradient.GraphCoverStatement
#print DefinableGradient.GraphArcStatement
#print DefinableGradient.KP.before
#print DefinableGradient.KP.FullArc
#print DefinableGradient.KP.region
#print DefinableGradient.KP.Height
#print DefinableGradient.KP.Band
#print DefinableGradient.KP.Standard
#print DefinableGradient.KP.LRegular
#print DefinableGradient.KP.QuasiConvex
#print DefinableGradient.KP.Lemma11
#print DefinableGradient.KP.Embedded
#print DefinableGradient.KP.Stratifies
#print DefinableGradient.KP.fiber
#print DefinableGradient.KP.Proposition14
#print DefinableGradient.KP.Exact
#print DefinableGradient.KP.Piece
#print DefinableGradient.KP.sheet
#print DefinableGradient.KP.controlled
#check @DefinableGradient.KP.Standard.point
#check @DefinableGradient.KP.Standard.graph
#check @DefinableGradient.KP.Standard.band
#check @DefinableGradient.KP.Band.full
#check @DefinableGradient.KP.Band.between
#check @DefinableGradient.KP.Band.above
#check @DefinableGradient.KP.Band.below
