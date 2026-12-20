module

public import DefinableGradient.CoverArcs
public import DefinableGradient.CoverPatch
public import DefinableGradient.CoverFamily
public import DefinableGradient.CoverSectionRotation

/-! # The two Kurdyka–Parusiński statements cited in Lemma 2.37 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum

variable {n m r p : ℕ} {C : ℝ≥0} {E : Set (Point m)}

/-- Lemma 2.37 (pre:cover). KP §1, (1.1), pp. 141–142. A relative derivative is represented by a
bounded ambient linear form. On a C¹ submanifold its restriction to the
tangent space is the differential. One can extend with the same norm
by orthogonal projection onto that space. -/
def Height (C : ℝ≥0) (E : Set (Point m)) (f : Point m → ℝ) : Prop :=
  ContDiffOn ℝ 1 f E ∧ ∀ x ∈ E, ∃ D : Point m →L[ℝ] ℝ,
    HasFDerivWithinAt f D E x ∧ ‖D‖ ≤ C

/-- Lemma 2.37 (pre:cover).
KP §1, including the infinite extremes of the CD construction on p. 147. -/
inductive Band (C : ℝ≥0) (E : Set (Point m)) : (Point m → Set ℝ) → Prop where
  | full : Band C E fun _ ↦ univ
  | above {f} (hf : Height C E f) : Band C E fun x ↦ Ioi (f x)
  | below {g} (hg : Height C E g) : Band C E fun x ↦ Iio (g x)
  | between {f g} (hf : Height C E f) (hg : Height C E g)
      (hlt : ∀ x ∈ E, f x < g x) : Band C E fun x ↦ Ioo (f x) (g x)

/-- Lemma 2.37 (pre:cover). Nonempty standard L-regular cells, KP pp. 141–142. The index counts
the number of bands in the recursion. Definability is separate. -/
inductive Standard (C : ℝ≥0) : {m : ℕ} → Set (Point m) → ℕ → Prop where
  | point : Standard C (univ : Set (Point 0)) 0
  | graph {m r : ℕ} {E : Set (Point m)} {f : Point m → ℝ}
      (base : Standard C E r) (hf : Height C E f) :
      Standard C ((fun x ↦ concatenate x (singletonCoord (f x))) '' E) r
  | band {m r : ℕ} {E : Set (Point m)} {I : Point m → Set ℝ}
      (base : Standard C E r) (hi : Band C E I) :
      Standard C {z : Point (m + 1) | ∃ x ∈ E, ∃ t ∈ I x,
        z = concatenate x (singletonCoord t)} (r + 1)

/-- Lemma 2.37 (pre:cover).
KP p. 142, L-regularity up to an orthogonal map, including the empty set. -/
def LRegular (C : ℝ≥0) (E : Set (Point n)) : Prop :=
  E = ∅ ∨ ∃ (R : Point n ≃ₗᵢ[ℝ] Point n) (r : ℕ), Standard C (R '' E) r

/-- Lemma 2.37 (pre:cover). KP p. 141. Whitney paths are piecewise C¹. Their length is the
supremum over polygonal sums. -/
def QuasiConvex (M : ℝ≥0) (E : Set (Point n)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∃ γ : ℝ → Point n, γ 0 = x ∧ γ 1 = y ∧
    MapsTo γ (Icc 0 1) E ∧ ContinuousOn γ (Icc 0 1) ∧
    (∃ T : Set ℝ, T.Finite ∧ ContDiffOn ℝ 1 γ (Ioo 0 1 \ T)) ∧
    eVariationOn γ (Icc 0 1) < ⊤ ∧
    (eVariationOn γ (Icc 0 1)).toReal ≤ M * ‖y - x‖

/-- Lemma 2.37 (pre:cover).
KP Lemma 1.1, including the closure clause. External statement only. -/
def Lemma11 : Prop :=
  ∀ (n : ℕ) (C : ℝ≥0) (E : Set (Point n)), LRegular C E →
    QuasiConvex ((C + 1) ^ (n - 1)) E ∧ QuasiConvex ((C + 1) ^ (n - 1)) (closure E)

/-- Lemma 2.37 (pre:cover).
Embedded C¹ submanifold via ambient local C¹ changes of coordinates. -/
def Embedded (A : Set (Point n)) : Prop :=
  ∃ d ≤ n, ∀ x ∈ A, ∃ e : OpenPartialHomeomorph (Point n) (Point n),
    x ∈ e.source ∧ ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
    ∀ z ∈ e.source, z ∈ A ↔ ∀ i : Fin n, d ≤ i.val → e z i = 0

/-- Lemma 2.37 (pre:cover).
KP p. 142. Empty fibers are omitted when imposing the frontier condition. -/
def Stratifies {q : ℕ} (B : Fin q → Set (Point n)) : Prop :=
  (∀ x, ∃ i, x ∈ B i) ∧
  (∀ i, (B i).Nonempty → Embedded (B i) ∧ dimension (closure (B i) \ B i) < dimension (B i)) ∧
  ∀ i k, Disjoint (B i) (closure (B k)) ∨ B i ⊆ closure (B k)

/-- Lemma 2.37 (pre:cover). KP p. 142, fiber over the last p coordinates. -/
def fiber (n p : ℕ) (A : Set (Point (n + p))) (t : Point p) : Set (Point n) :=
  {x | concatenate x t ∈ A}

/-- Lemma 2.37 (pre:cover). KP Proposition 1.4, p. 143.
All parameters share the same indices and rotations. The bound depends
only on ambient dimension. Empty fibers follow Remark 1.5. -/
def Proposition14 : Prop :=
  ∀ n : ℕ, ∃ C : ℝ≥0, ∀ (S : OMinimal) (p k : ℕ)
    (A : Fin k → Set (Point (n + p))), (∀ l, S.DefSet (A l)) →
    ∃ (q : ℕ) (B : Fin q → Set (Point (n + p))) (R : Fin q → Point n ≃ₗᵢ[ℝ] Point n),
      (∀ i, S.DefSet (B i)) ∧ Pairwise (fun i l ↦ Disjoint (B i) (B l)) ∧
      (∀ t : Point p, ∀ i, fiber n p (B i) t = ∅ ∨ ∃ r, Standard C (R i '' fiber n p (B i) t) r) ∧
      (∀ t : Point p, Stratifies (fun i ↦ fiber n p (B i) t)) ∧
      ∀ l, ∃ J : Set (Fin q), ∀ t : Point p, fiber n p (A l) t = ⋃ i ∈ J, fiber n p (B i) t

#print axioms Height
#print axioms Band
#print axioms Standard
#print axioms LRegular
#print axioms QuasiConvex
#print axioms Lemma11
#print axioms Embedded
#print axioms Stratifies
#print axioms fiber
#print axioms Proposition14

end DefinableGradient.KP
