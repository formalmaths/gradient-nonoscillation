import DefinableGradient
open DefinableGradient
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
#print GraphCoverStatement
#print OMinimal
#print OMinimal.DefSet
#print OMinimal.DefMap
#print FiniteConvexUnion
#print Point
#print dimension
#print SplitCoords
#print concatenate
#print dropLast
#print singletonCoord
#print LipschitzWith
#print LipschitzOnWith
#print LinearIsometryEquiv
#check @Extension.graph_extension
#print GraphArcStatement
#check @graph_arc_original
#check @main_without_frame
#print axioms Extension.graph_extension
#print axioms graph_arc_original
#print axioms main_without_frame
#print Cover.ProjectionPieces
#print Cover.LocalBound
#print Cover.Whitney
#print Cover.DensePieces
#print Cover.Transverse
#print Cover.Directed
#check @Cover.smooth_sheets
#check @Cover.open_bands
#check @Cover.directed_cover
#check @Cover.open_whitney
#check @Cover.hypersurface_whitney
#check @Cover.projections_of_whitney
#check @Cover.ProjectionPieces.exact_union
#check @Cover.piece_graph
#check @Cover.extend_piece
#check @Cover.ProjectionPieces.cover
#print Cover.graph_cover_of_whitney
#print graph_cover
#check @graph_cover
#check (graph_cover : ∀ (S : OMinimal) (n : ℕ+) (j : ℕ) (E : Set (Point n)),
  S.DefSet E → dimension E ≤ (j : EReal) → j < n.val →
  ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n) (h : Fin p → Point j → Point (n.val - j)),
    (∀ i, S.DefMap Set.univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
    ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u))
#print minimal_of_sign_graphs
#print start_of_sign_graphs
#print rank_of_sign_graphs
#print block_without_graph_cover
#print main_without_graph_cover
#check @main_without_graph_cover
#check (main_without_graph_cover : ScalarCounts.SignGraphsStatement → Polar.OrderStatement →
  Polar.ExclusionStatement → AnnularIncidenceStatement ∧ AmbientIncidenceStatement ∧
    EuclideanIncidenceStatement ∧ LocalIncidenceStatement)
#print axioms Cover.open_whitney
#print axioms Cover.graph_cover_of_whitney
#print axioms graph_cover
#print axioms minimal_of_sign_graphs
#print axioms start_of_sign_graphs
#print axioms rank_of_sign_graphs
#print axioms block_without_graph_cover
#print axioms main_without_graph_cover
#print ScalarCounts.SignGraphsStatement
#print ScalarCounts.SignGraphs
#print Polar.OrderStatement
#print Polar.ExclusionStatement
#print AnnularIncidenceStatement
#print AmbientIncidenceStatement
#print EuclideanIncidenceStatement
#print LocalIncidenceStatement
set_option pp.all true
set_option pp.explicit true
#print GraphCoverStatement
#check @graph_cover
#check @main_without_graph_cover
#print graph_cover
#print main_without_graph_cover
