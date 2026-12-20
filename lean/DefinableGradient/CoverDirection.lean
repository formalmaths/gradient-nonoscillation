module

public import DefinableGradient.CoverVerticalTests

/-! # Quantitative transversality for boundary pieces -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover), separation of local secants from a direction. -/
def Transverse {n : ℕ} (A : Set (Point n)) (v : Point n) (K : ℝ) (z : Point n) : Prop :=
  ∀ᶠ w in 𝓝[A] z, ∀ s : ℝ, |s| ≤ K * ‖w - z - s • v‖

/-- Lemma 2.37 (pre:cover), the directional property used at KP Lemma 1.17. -/
def Directed {n : ℕ} (S : OMinimal) (U : Set (Point n)) (v : Point n) : Prop :=
  v ≠ 0 ∧ ∃ P : Set (Set (Point n)), P.Finite ∧ frontier U ⊆ ⋃₀ P ∧
    ∀ A ∈ P, S.DefSet A ∧ ∃ K : ℝ, 0 < K ∧ ∀ z ∈ A, Transverse A v K z

#print axioms Transverse
#print axioms Directed

end DefinableGradient.Cover
