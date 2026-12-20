module

public import DefinableGradient.DecayAtEndpoint
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definable sets in Euclidean space

Functions are ambient representatives. Graphs, regularity hypotheses and evaluations
are restricted to their indicated domains. Zero-dimensional definability is assigned
separately and imposes no extra condition on the positive-dimensional families.
-/

@[expose] public section

noncomputable section
open Set WithLp
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient

/-- The finite union convention of Theorem 1.1 (thm:finite-union) and
Definition 1.4(v) (definition:o-minimal-structure). -/
def FiniteConvexUnion (E : Set ℝ) : Prop :=
  ∃ P : Set (Set ℝ), P.Finite ∧ (∀ C ∈ P, Convex ℝ C) ∧ ⋃₀ P = E

/-- Definition 1.4(iii) (definition:o-minimal-structure), concatenate coordinates. -/
def concatenate {n m : ℕ} (x : Point n) (y : Point m) : Point (n + m) :=
  toLp 2 (Fin.append x.ofLp y.ofLp)

/-- Definition 1.4(iv) (definition:o-minimal-structure), omit the final coordinate. -/
def dropLast {n : ℕ} (x : Point (n + 1)) : Point n :=
  toLp 2 (fun i : Fin n ↦ x i.castSucc)

/-- Definition 1.4(v) (definition:o-minimal-structure), identify ℝ with ℝ¹. -/
def singletonCoord (t : ℝ) : Point 1 := toLp 2 (fun _ ↦ t)

/-- Definition 1.4 (definition:o-minimal-structure). Only the five defining
conditions of the manuscript are fields. No cell decomposition is assumed. -/
structure OMinimal where
  sets : (n : ℕ) → 0 < n → Set (Set (Point n))
  polynomial : ∀ {n} (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ)
    (I : Set ℝ), Convex ℝ I →
    {x : Point n | MvPolynomial.eval x.ofLp p ∈ I} ∈ sets n hn
  boolean : ∀ {n} (hn : 0 < n) {A B}, A ∈ sets n hn → B ∈ sets n hn →
    A ∩ B ∈ sets n hn ∧ A ∪ B ∈ sets n hn ∧ A \ B ∈ sets n hn
  product : ∀ {n m} (hn : 0 < n) (hm : 0 < m) {A B},
    A ∈ sets n hn → B ∈ sets m hm →
    Set.image2 concatenate A B ∈ sets (n + m) (by omega)
  projection : ∀ {n} (hn : 0 < n) {A}, A ∈ sets (n + 1) (Nat.succ_pos n) →
    dropLast '' A ∈ sets n hn
  line : ∀ {A}, A ∈ sets 1 Nat.one_pos → FiniteConvexUnion (singletonCoord ⁻¹' A)

namespace OMinimal

variable (S : OMinimal) {n m : ℕ}

/-- Definitions 1.5(i) (definition:definable-set) and 2.1(i) (def:point). -/
def DefSet (A : Set (Point n)) : Prop :=
  if h : 0 < n then A ∈ S.sets n h else A = ∅ ∨ A = univ

/-- Definitions 1.5(ii) (definition:definable-function) and 2.1(ii) (def:point).
Graph in the concatenated coordinates of dimension n + m. -/
def DefMap (U : Set (Point n)) (f : Point n → Point m) : Prop :=
  S.DefSet ((fun x ↦ concatenate x (f x)) '' U)

/-- Definition 1.5(ii) (definition:definable-function) with scalar target. -/
def DefScalar (U : Set (Point n)) (f : Point n → ℝ) : Prop :=
  S.DefMap U (singletonCoord ∘ f)

/-- Definition 1.5(ii) (definition:definable-function) for a matrix target. -/
def DefMatrix (U : Set (Point n)) (M : Point n → Mat n) : Prop :=
  S.DefMap (m := n * n) U fun x ↦
    toLp 2 (fun i ↦ M x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

/-- Definition 1.6(i) (definition:locally-definable-set), on an open U with A ⊆ U. -/
def LocalSet (U A : Set (Point n)) : Prop :=
  ∀ q ∈ U, ∃ ε : ℝ, 0 < ε ∧ S.DefSet (A ∩ Metric.ball q ε)

/-- Definition 1.6(ii) (definition:locally-definable-function), on an open U. -/
def LocalMap (U : Set (Point n)) (f : Point n → Point m) : Prop :=
  ∀ q ∈ U, ∃ ε : ℝ, 0 < ε ∧ S.DefMap (U ∩ Metric.ball q ε) f

/-- Definition 2.7(i) (def:native). -/
abbrev Native := @DefSet S n

/-- Definition 2.7(ii) (def:native). -/
abbrev NativeMap := @DefMap S n m

/-- Definition 2.7(iii) (def:native), on a native domain. -/
def NativeObservation {q : ℕ+} (V : Set (Point n)) (f : Point n → Point q) : Prop :=
  S.DefSet V ∧ S.DefMap V f

/-- Definition 2.7(iv) (def:native), equality of indicators on V. -/
def NativePredicate (V : Set (Point n)) (f : Point n → ℝ) : Prop :=
  S.DefSet V ∧ ∃ E ⊆ V, S.DefSet E ∧ EqOn f (E.indicator (fun _ ↦ (1 : ℝ))) V

/-- Definition 2.1(i) (def:point), the zero-dimensional clause. -/
theorem defSet_zero (A : Set (Point 0)) : S.DefSet A ↔ A = ∅ ∨ A = univ := by
  simp [DefSet]

/-- Definition 1.5(i) (definition:definable-set), the positive-dimensional clause. -/
theorem defSet_pos (hn : 0 < n) (A : Set (Point n)) :
    S.DefSet A ↔ A ∈ S.sets n hn := by
  simp [DefSet, hn]

end OMinimal

/-- Definition 2.8(i) (def:admissible), for a chart on V and a state u in V. -/
def Admissible {d q : ℕ+} (Ω : Set (Point d)) (Φ : Point q → Point d)
    (u : Point q) : Prop := Φ u ∈ Ω

/-- Definition 2.8(ii) (def:admissible). Both chart and energy domains are retained. -/
def FullLevel {d q : ℕ+} (Ω : Set (Point d)) (V : Set (Point q))
    (Φ : Point q → Point d) (a : ℝ) (F : Point d → ℝ) (H : Set (Point q)) : Prop :=
  H = {u ∈ V | Φ u ∈ Ω ∧ F (Φ u) = a}

/-- Definition 2.2 (def:dimension). The o-minimal dimension of a set is the
largest number of coordinates in a projection with interior. The empty supremum
in the extended reals is minus infinity. -/
def dimension {n : ℕ} (A : Set (Point n)) : EReal :=
  sSup {r : EReal | ∃ k : ℕ, ∃ i : Fin k ↪ Fin n,
    r = (k : EReal) ∧ (interior ((fun x : Point n ↦
      (toLp 2 fun j : Fin k ↦ x (i j) : Point k)) '' A)).Nonempty}

/-- Definition 2.2(i) (def:dimension). -/
theorem dimension_empty {n : ℕ} : dimension (∅ : Set (Point n)) = ⊥ := by
  simp [dimension]

/-- Definition 2.2(ii) (def:dimension). -/
theorem dimension_point : dimension (univ : Set (Point 0)) = 0 := by
  unfold dimension
  apply le_antisymm
  · apply sSup_le
    rintro r ⟨k, i, rfl, _⟩
    have hk : k ≤ 0 := by simpa using Fintype.card_le_of_embedding i
    simp [Nat.eq_zero_of_le_zero hk]
  · apply le_sSup
    refine ⟨0, Function.Embedding.refl _, by simp, ?_⟩
    have h : (fun x : Point 0 ↦ (toLp 2 fun j : Fin 0 ↦ x j : Point 0)) = id := by
      funext x
      rfl
    change (interior ((fun x : Point 0 ↦ (toLp 2 fun j : Fin 0 ↦ x j : Point 0)) '' univ)).Nonempty
    rw [h, image_id, interior_univ]
    exact univ_nonempty

/-- Definition 2.2(iii) (def:dimension). -/
theorem det_point (A : Mat 0) : A.det = 1 := by
  exact Matrix.det_isEmpty

/-- Definition 2.19 (def:wall). -/
def IsWall {m : ℕ} (S : OMinimal) (D : Set (Point m)) : Prop :=
  D.Nonempty ∧ IsClosed D ∧ S.DefSet D ∧ dimension D < (m : EReal)

#print axioms OMinimal.defSet_zero
#print axioms OMinimal.defSet_pos
#print axioms dimension_empty
#print axioms dimension_point
#print axioms det_point
end DefinableGradient
