module

public import DefinableGradient.CoverAssembly
public import DefinableGradient.ArcOriginal
import Mathlib.Tactic.Positivity

/-! # From the short arcs of Lemma 2.37 to the finite graph cover -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

variable {n j : ℕ} {S : OMinimal} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover), the endpoints, length and derivative conditions
of eq:graph-length and eq:graph-slope used for a single coordinate. Only
the scalar endpoints and the variation of the base enter eq:graph-K. -/
def ShortArc (S : OMinimal) (A M : ℝ) (x y : Point n) (i : Fin n) : Prop :=
  ∃ (α : ℝ → Point i.val) (g : ℝ → ℝ),
    let I := Icc (0 : ℝ) 1
    ContinuousOn α I ∧ ContinuousOn g I ∧
    S.DefMap (singletonCoord '' I) (fun t ↦ α (t 0)) ∧
    S.DefScalar (singletonCoord '' I) (fun t ↦ g (t 0)) ∧
    g 0 = x i ∧ g 1 = y i ∧ eVariationOn α I < ⊤ ∧
    (eVariationOn α I).toReal ≤ M * ‖toLp 2 (fun t : Fin i.val ↦ (x - y) (t.castLE i.isLt.le))‖ ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ α t → DifferentiableAt ℝ g t →
      |deriv g t| ≤ A * ‖deriv α t‖

/-- Lemma 2.37 (pre:cover), eq:graph-K and eq:graph-prefix via Lemma 2.36. -/
theorem prefix_of_arcs {F : Finset (Fin n)} {A M : ℝ} (ha : 0 ≤ A)
    (harc : ∀ x ∈ E, ∀ y ∈ E, ∀ i : Fin n, i ∉ F → ShortArc S A M x y i) :
    PrefixBound E F (A * M) := by
  intro x hx y hy i hi
  obtain ⟨α,g,hα,hg,hdα,hdg,h0,h1,hfin,hlen,hd⟩ := harc x hx y hy i hi
  have hk := graph_arc_original S i.val A ha α g hα hg hdα hdg hfin hd
  rw [h0,h1,abs_sub_comm] at hk
  rw [mul_assoc]
  exact hk.trans (mul_le_mul_of_nonneg_left hlen ha)

/-- Lemma 2.37 (pre:cover). Conditional on the pieces
and arc bounds of the first paragraph of the proof. -/
theorem cover_of_arcs (hj : j < n)
    {P : Set ((Point n ≃ₗᵢ[ℝ] Point n) × Set (Point n))} (hp : P.Finite)
    (hc : ∀ x ∈ insert 0 E, ∃ q ∈ P, q.1 x ∈ q.2)
    (hd : ∀ q ∈ P, S.DefSet q.2 ∧ q.2.Nonempty ∧
      ∃ (F : Finset (Fin n)) (A M : ℝ), F.card ≤ j ∧ 1 ≤ A ∧ 1 ≤ M ∧
        ∀ x ∈ q.2, ∀ y ∈ q.2, ∀ i : Fin n, i ∉ F → ShortArc S A M x y i) :
    ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n) (h : Fin p → Point j → Point (n - j)),
      (∀ i, S.DefMap univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
      ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u) := by
  apply assemble hj hp (fun x hx ↦ hc x (mem_insert_of_mem _ hx))
  intro a ha
  obtain ⟨h1,h2,F,A,M,hF,hA,hM,h⟩ := hd a ha
  exact ⟨h1,h2,F,A*M,hF,by positivity,prefix_of_arcs (by positivity) h⟩

#print axioms ShortArc
#print axioms prefix_of_arcs
#print axioms cover_of_arcs

end DefinableGradient.Cover
