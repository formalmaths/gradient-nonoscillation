module

public import DefinableGradient.RankOne
public import DefinableGradient.DefinableProjection
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The graph cover and the lower-dimensional alternatives
-/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient
open Time Blocks

/-- Lemma 2.36 (lem:graph-arc). The arc length is the supremum of
polygonal sums. Its finiteness is assumed before conversion to a real. -/
def GraphArcStatement : Prop :=
  ∀ (S : OMinimal) (m : ℕ) (A : ℝ), 0 ≤ A →
  ∀ (α : ℝ → Point m) (g : ℝ → ℝ),
  let I := Icc (0 : ℝ) 1
  ContinuousOn α I → ContinuousOn g I →
  S.DefMap (singletonCoord '' I) (fun x ↦ α (x 0)) →
  S.DefScalar (singletonCoord '' I) (fun x ↦ g (x 0)) →
  eVariationOn α I < ⊤ →
  (∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ α t → DifferentiableAt ℝ g t →
    |deriv g t| ≤ A * ‖deriv α t‖) →
  |g 1 - g 0| ≤ A * (eVariationOn α I).toReal

/-- Lemma 2.37 (pre:cover). Apply R to the point, equivalently apply its
transpose to the graph. -/
def GraphCoverStatement : Prop :=
  ∀ (S : OMinimal) (n : ℕ+) (j : ℕ) (E : Set (Point n)), S.DefSet E →
  dimension E ≤ (j : EReal) → j < n.val →
  ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n) (h : Fin p → Point j → Point (n.val - j)),
    (∀ i, S.DefMap univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
    ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u)

/-- Lemma 2.39 (lem:scalar-crossing). Every positive dimension is m + 1.
The last coordinate of x is y and the first m coordinates form b. -/
def ScalarCrossingStatement : Prop :=
  ∀ (S : OMinimal) (m : ℕ) (J : Set ℝ) (𝓓 : Set (Set ℝ)), IsTimeFilter J 𝓓 →
  ∀ (A : Set (Point (m + 1))), S.DefSet A →
  ∀ (Y : Point (m + 1) → Point (m + 1)), S.DefMap univ Y →
  ∀ (x : ℝ → Point (m + 1)), ContDiffOn ℝ 1 x J →
  (∀ t ∈ J, HasDerivAt x (Y (x t)) t) →
  CompleteOpenType S J 𝓓 J (OMinimal.fstCoord m 1 ∘ x) →
  ∃ D ∈ 𝓓, ∃ M : ℕ+, ∀ I, IsBlock J I → I ⊆ D → chains x A I (M.val + 1) = ∅

/-- Lemma 2.43 (lem:graph-lower). The inverse Lipschitz estimate is on E,
without any forward Lipschitz or boundedness assumption on γ. -/
def GraphLowerStatement : Prop :=
  ∀ (S : OMinimal) (d m : ℕ+) (j : ℕ) (R : Point d ≃ₗᵢ[ℝ] Point d), j < m.val → m ≤ d →
  ∀ (J : Set ℝ) (𝓓 : Set (Set ℝ)), IsTimeFilter J 𝓓 →
  ∀ (E : Set (Point m)), S.DefSet E →
  ∀ γ : Point m → Point d, S.DefMap E γ → InjOn γ E →
  (∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ E, ∀ b ∈ E, dist a b ≤ C * dist (γ a) (γ b)) →
  ∀ (x : ℝ → Point d) (Q : ℝ → Point m), MapsTo Q J E →
  CompleteOpenType S J 𝓓 J Q → Clearance S 𝓓 J Q (fun t ↦ ‖x t - γ (Q t)‖) →
  ∀ h : Point j → Point (d.val - j), S.DefMap univ h → (∃ C, LipschitzWith C h) →
  ∀ Z : Point d → Point (d.val - j),
  (∀ x u v, SplitCoords (R x) u v → Z x = v - h u) → HasLimitingDirection 𝓓 J (Z ∘ x)

end DefinableGradient
