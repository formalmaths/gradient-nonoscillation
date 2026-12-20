module

public import DefinableGradient.CoverUniform
public import DefinableGradient.CoverDirection

/-! # Open bands with optional finite endpoints -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

variable {m n : ℕ}

/-- Lemma 2.37 (pre:cover). Finite covers up to closure by subsets having P. -/
def DensePieces (P : Set (Point n) → Prop) (U : Set (Point n)) : Prop :=
  ∃ T : Set (Set (Point n)), T.Finite ∧ (∀ W ∈ T, W ⊆ U ∧ P W) ∧ U ⊆ closure (⋃₀ T)

/-- Lemma 2.37 (pre:cover). The flags say which endpoints are finite. -/
def band (D : Set (Point m)) (a b : Bool) (f g : Point m → ℝ) : Set (Point (m + 1)) :=
  {z | ∃ x ∈ D, ∃ t : ℝ, (a = true → f x < t) ∧ (b = true → t < g x) ∧
    z = concatenate x (singletonCoord t)}

/-- Lemma 2.37 (pre:cover), the open bands used in both passes of the
decomposition. Finite endpoint graphs belong to the original frontier. -/
def OpenBand (S : OMinimal) (U W : Set (Point (m + 1))) : Prop :=
  ∃ (D : Set (Point m)) (a b : Bool) (f g : Point m → ℝ),
    S.DefSet D ∧ IsOpen D ∧ S.DefScalar univ f ∧ S.DefScalar univ g ∧
    ContDiffOn ℝ 1 f D ∧ ContDiffOn ℝ 1 g D ∧
    (a = true → b = true → ∀ x ∈ D, f x < g x) ∧
    (a = true → ∀ x ∈ D, concatenate x (singletonCoord (f x)) ∈ frontier U) ∧
    (b = true → ∀ x ∈ D, concatenate x (singletonCoord (g x)) ∈ frontier U) ∧
    W = band D a b f g

#print axioms DensePieces
#print axioms band
#print axioms OpenBand

end DefinableGradient.Cover
