module

public import DefinableGradient.ObservationOriginalPartition
public import DefinableGradient.ObservationOriginalVariation
import Mathlib.Tactic.Linarith

/-! # Lemma 8.4. Piecewise monotonicity and the variation of an observation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations
open Matrix OMinimal Formula Minimum NormalChart Blocks

/-- Lemma 8.4 (lem:obs-pieces). Original proof via smooth cell charts,
the field derivative sign partition, and internal and exiting sample steps. -/
theorem observation_pieces_original : ObservationPiecesStatement := by
  intro S n q D hD f Y hf hY I _ _ x hx E g α ha hder
  obtain ⟨𝓐, hp, hfin, hd, hpiece⟩ := Pieces.partition n.pos q.pos hD hf hY
  have hs : ∀ A ∈ 𝓐, ∀ K ⊆ E, Convex ℝ K → x '' K ⊆ A → SignedMonotone g K := by
    intro A hA K hK hc hm
    exact Pieces.signed hx ha hder (hpiece A hA) hK hc hm
  refine ⟨𝓐, hp, hfin, hd, hs, ?_⟩
  intro H _ _ P hP hne hK hfP hb hcover
  apply Pieces.variation hne hb hP hfP
  intro L hL
  obtain ⟨A, hA, hm⟩ := hcover L hL
  obtain ⟨hl, hc⟩ := hK L hL
  exact ⟨hc, hs A hA L hl hc hm⟩

#print ObservationPiecesStatement
#check @observation_pieces_original

#print axioms observation_pieces_original

end DefinableGradient.Observations
