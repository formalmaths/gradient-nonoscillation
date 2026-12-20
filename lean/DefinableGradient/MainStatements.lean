module

public import DefinableGradient.Definitions
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

/-! # Statements of the introduction

The proofs are assembled in `IncidenceOriginal` and `LocalOriginal`.
The gradient convention in §1 has the opposite sign from Setting 2.6.
-/

@[expose] public section

noncomputable section
open Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient

/-- The sign set in Theorem 1.3 (nri:unified). -/
def IsSign (z : ℝ) : Prop := z = -1 ∨ z = 1

/-- Theorem 1.3 (nri:unified), symmetric positive definite matrices on a domain. -/
def MetricValues {d : ℕ} (U : Set (Point d)) (M : Point d → Mat d) : Prop :=
  ∀ x ∈ U, M x = (M x).transpose ∧ (M x).PosDef

/-- Corollary 1.2 (cor:locally-definable) and Theorem 1.3 (nri:unified).
For nonnegative r, liminf r = 0 at the oriented end. Quantification over
interior tails also covers infinite endpoints, ignoring the endpoint itself. -/
def LowerLimitZero (I : Set ℝ) (z : ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ s ∈ interior I, ∃ t ∈ interior I, 0 < z * (t - s) ∧ r t < δ

/-- Theorem 1.1 (thm:finite-union). -/
def EuclideanIncidenceStatement : Prop :=
  ∀ (S : OMinimal) (n : ℕ+) (U : Set (Point n)), IsOpen U →
  ∀ F : Point n → ℝ, ContDiffOn ℝ 1 F U → S.DefScalar U F →
  ∀ A : Set (Point n), A ⊆ U → S.DefSet A →
  ∀ I : Set ℝ, Convex ℝ I → (interior I).Nonempty →
  ∀ θ : ℝ → Point n, ContDiffOn ℝ 1 θ I → MapsTo θ I U →
  (∀ t ∈ I, HasDerivWithinAt θ (gradient F (θ t)) I t) →
  FiniteConvexUnion (I ∩ θ ⁻¹' A)

/-- Corollary 1.2 (cor:locally-definable). -/
def LocalIncidenceStatement : Prop :=
  ∀ (S : OMinimal) (n : ℕ+) (U : Set (Point n)), IsOpen U →
  ∀ F : Point n → ℝ, ContDiffOn ℝ 1 F U → S.LocalMap U (singletonCoord ∘ F) →
  ∀ A : Set (Point n), A ⊆ U → S.LocalSet U A →
  ∀ I : Set ℝ, Convex ℝ I → ∀ s ∈ interior I, ∀ z : ℝ, IsSign z →
  ∀ a ∈ U, ∀ θ : ℝ → Point n, ContDiffOn ℝ 1 θ I → MapsTo θ I U →
  (∀ t ∈ I, HasDerivWithinAt θ (gradient F (θ t)) I t) →
  LowerLimitZero I z (fun t ↦ ‖θ t - a‖) →
  FiniteConvexUnion ((I ∩ θ ⁻¹' A) ∩ {t | 0 ≤ z * (t - s)})

/-- Theorem 1.3 (nri:unified). The metric gradient as an actual matrix action. -/
def metricGradient {n : ℕ} (M : Point n → Mat n) (F : Point n → ℝ) (x : Point n) :
    Point n := Matrix.toEuclideanLin (M x)⁻¹ (gradient F x)

/-- Theorem 1.3 (nri:unified). The statement retains the arbitrary values of j
and Q at zero and tests the matrix action on nonzero vectors. -/
def AmbientIncidenceStatement : Prop :=
  ∀ (S : OMinimal) (n : ℕ+) (U : Set (Point n)), IsOpen U →
  ∀ F : Point n → ℝ, ContDiffOn ℝ 1 F U → S.DefScalar U F →
  ∀ A : Set (Point n), A ⊆ U → S.DefSet A →
  ∀ M : Point n → Mat n, MetricValues U M → S.DefMatrix U M → LocallyLipschitzOn U M →
  ∀ I : Set ℝ, Convex ℝ I → ∀ ε : ℝ, 0 < ε →
  ∀ s ∈ interior I, ∀ T ∈ interior I, ∀ z v : ℝ, IsSign z → IsSign v →
  ∀ (p : Point n) (θ : ℝ → Point n), ContDiffOn ℝ 1 θ I → MapsTo θ I U →
  (∀ t ∈ I, HasDerivWithinAt θ (metricGradient M F (θ t)) I t) →
  ∀ ι : Point n → Point n, ι p = 0 →
  (∀ x, x ≠ p → ι x = ‖x - p‖ ^ (v - 1) • (x - p)) →
  let B : Set (Point n) := Metric.ball 0 ε
  let Ω := (ι '' (U \ {p})) ∩ B
  ∀ (j : Point n → Point n) (Q : Point n → Mat n),
  (∀ y w, y ≠ 0 → w ≠ 0 →
    j y = p + ‖y‖ ^ (v - 1) • y ∧
    Matrix.toEuclideanLin (Q y) w = w + ((v - 1) * ‖y‖ ^ (-2 : ℝ) * ⟪y, w⟫) • y) →
  LowerLimitZero I z (fun t ↦ ‖ι (θ t)‖) →
  ∀ a : Point n → ℝ, (∀ y ∈ Ω, 0 < a y) → S.DefScalar Ω a →
  ∀ N : Point n → Mat n, MetricValues B N → S.DefMatrix B N → LocallyLipschitzOn B N →
  (∀ y ∈ Ω, N y = a y • (Q y * M (j y) * Q y)) →
  (∀ t ∈ interior I, 0 ≤ z * (t - T) → -v - 1 < ‖θ t - p‖) →
  FiniteConvexUnion ((I ∩ θ ⁻¹' A) ∩ {t | 0 ≤ z * (t - s)})

/-- Theorem 1.1 (thm:finite-union), final assembly.
This is just the final implication of the proof. -/
theorem assemble_sides (E : Set ℝ) (s : ℝ)
    (h : ∀ z : ℝ, IsSign z → FiniteConvexUnion (E ∩ {t | 0 ≤ z * (t - s)})) :
    FiniteConvexUnion E := by
  obtain ⟨P, hp, cp, ep⟩ := h (-1) (Or.inl rfl)
  obtain ⟨Q, hq, cq, eq⟩ := h 1 (Or.inr rfl)
  refine ⟨P ∪ Q, hp.union hq, fun C hC ↦ hC.elim (cp C) (cq C), ?_⟩
  rw [sUnion_union, ep, eq]
  ext t
  simp only [mem_union, mem_inter_iff, mem_ofPred_eq, neg_one_mul, one_mul]
  exact ⟨fun h ↦ h.elim And.left And.left, fun ht ↦
    (le_total (t - s) 0).imp (fun h ↦ ⟨ht, neg_nonneg.mpr h⟩) (fun h ↦ ⟨ht, h⟩)⟩

#print axioms assemble_sides
end DefinableGradient
