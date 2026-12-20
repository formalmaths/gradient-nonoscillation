module
public import DefinableGradient.ScalarSide
public import DefinableGradient.ScalarCellWidth
public import DefinableGradient.ScalarOriginalWidth

/-! # Cylindrical decomposition for alternation over a scalar fiber -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open OMinimal Formula Minimum Generic

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-velocity and eq:scalar-collar.
Apply one-variable monotonicity on each side, choose the common width
definably, and select a cylindrical cell where it is continuous and all
the chosen signs are fixed. -/
theorem sign_collar_original : SignCollarStatement := by
  intro S m J 𝓓 ht A _ Y hY b hb G
  have stable (u) (hu : u ∈ G.U) (i : Fin G.p) (τ : Side) :=
    side_germ_monotonicity hY G.openU (G.smooth i) (G.defH i) hu τ
  obtain ⟨α,ha,hw⟩ := choose_width_of_stable G hY stable
  obtain ⟨V,hV,ho,hd,hl,_,hc,σ,hσ⟩ := width_on_cell G hY ht hb ha
  refine ⟨⟨V,hV,ho,hd,hl,α,fun u hu ↦ (hw u hu).1.1,ha,hc.continuousOn,σ,?_⟩⟩
  intro u hu i τ z hz hz'
  rw [← hσ u hu]
  exact match_pattern G (hw u (hV hu)) i τ z hz hz'

/-- Lemma 2.39 (lem:scalar-crossing), original proof through eq:scalar-signs,
eq:scalar-velocity, eq:scalar-collar and eq:scalar-changes. The chain
rule and the convex zero sets give the same bound 2p + 1 on every block. -/
theorem scalar_crossing_original : ScalarCrossingStatement := by
  intro S m J 𝓓 ht A hA Y hY x hx hderiv hb
  obtain ⟨G⟩ := sign_graphs S m J 𝓓 ht A hA (base m ∘ x) hb
  obtain ⟨C⟩ := sign_collar_original S m J 𝓓 ht A hA Y hY (base m ∘ x) hb G
  exact no_long_chain hx hderiv G C

#print axioms sign_collar_original
#print axioms scalar_crossing_original

end DefinableGradient.ScalarCounts
