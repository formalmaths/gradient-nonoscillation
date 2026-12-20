module

public import DefinableGradient.ArcDeriv
public import DefinableGradient.ArcPieces
public import DefinableGradient.ArcContinuity
public import DefinableGradient.ArcSum

/-!
# Variation along a definable arc, the subdivision proof

The one-dimensional smooth subdivision needed by Lemma 2.36 is proved
from the defining axioms, including continuity of the derivatives on the
smooth pieces. The separate argument by direct slope comparison is in GraphArc.
-/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient

/-- Lemma 2.36 (lem:graph-arc), the particular case of finite simultaneous
C¹ decomposition on a real interval. -/
theorem arc_subdivision (S : OMinimal) (m : ℕ) (α : ℝ → Point m) (g : ℝ → ℝ)
    (hc : ContinuousOn α (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hα : S.DefMap (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ α (x 0)))
    (hfg : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ g (x 0))) :
    ∃ E : Set ℝ, E.Finite ∧ ContDiffOn ℝ 1 α (Ioo 0 1 \ E) ∧
      ContDiffOn ℝ 1 g (Ioo 0 1 \ E) :=
  Arc.pieces S m α g hc hg hα hfg (Arc.deriv_def S) (Arc.finite_discont S)

/-- Lemma 2.36 (lem:graph-arc), original proof by smooth subdivision,
integration, passage to endpoints and addition of lengths. -/
theorem graph_arc_original : GraphArcStatement := by
  intro S m A hA α g I hc hg hα hfg hlen hd
  obtain ⟨E, hE, hα', hg'⟩ := arc_subdivision S m α g hc hg hα hfg
  exact Arc.of_pieces hc hg hE hα' hg' hlen.ne hA hd

#print axioms arc_subdivision
#print axioms graph_arc_original

end DefinableGradient
