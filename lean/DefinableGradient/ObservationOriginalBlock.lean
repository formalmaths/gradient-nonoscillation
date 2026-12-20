module

public import DefinableGradient.ObservationOriginal
public import DefinableGradient.RestrictedField
public import DefinableGradient.BlockOriginal
import Mathlib.Tactic.Linarith

/-! # Variation on blocks of the reference flow -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations
open Matrix OMinimal Formula Minimum NormalChart Blocks

/-- Corollary 8.6 (cor:obs-blocks).
Use the restricted metric field with Lemma 8.4, rule out unbounded
alternation by Theorem 2.22, then apply the finite block partition bound. -/
theorem block_variation_original : BlockVariationStatement :=
  block_variation_of_pieces_block observation_pieces_original block_original

#print BlockVariationStatement
#check @block_variation_original

#print axioms block_variation_original

end DefinableGradient.Observations
