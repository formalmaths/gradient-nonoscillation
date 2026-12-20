module

public import DefinableGradient.GraphStatements
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Local slope bounds on sets of any dimension -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover), a slope bound on the germ at each point of a set. -/
def LocalBound {m : ℕ} (E : Set (Point m)) (f : Point m → ℝ) (K : ℝ) : Prop :=
  ∀ x ∈ E, ∀ᶠ y in 𝓝[E] x, |f y - f x| ≤ K * ‖y - x‖

/-- Lemma 2.37 (pre:cover), the scalar consequence of the Whitney property.
The estimate is uniform in test functions with a common local slope bound. -/
def Whitney {m : ℕ} (E : Set (Point m)) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Point m → ℝ, LocalBound E f K →
    ∀ x ∈ E, ∀ y ∈ E, |f x - f y| ≤ C * ‖x - y‖

/-- Lemma 2.37 (pre:cover), a regular parametrization of a nonempty patch. -/
def Patch {n : ℕ} (E : Set (Point n)) (r : ℕ) : Prop :=
  ∃ (V : Set (Point r)) (f : Point r → Point n), IsOpen V ∧ V.Nonempty ∧
    ContDiffOn ℝ 1 f V ∧ MapsTo f V E ∧ ∀ x ∈ V, Function.Injective (fderiv ℝ f x)

#print axioms LocalBound
#print axioms Whitney
#print axioms Patch

end DefinableGradient.Cover
