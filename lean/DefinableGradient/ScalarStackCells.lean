module

public import DefinableGradient.ScalarCounts

/-! # The sections and open intervals in a cylindrical stack -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.ScalarCounts

variable {m p : ℕ}

/-- Lemma 2.39 (lem:scalar-crossing), the section cell at the i-th height. -/
def stackSection (U : Set (Point m)) (h : Fin p → Point m → ℝ) (i : Fin p) :
    Set (Point (m + 1)) :=
  (fun x ↦ concatenate x (singletonCoord (h i x))) '' U

/-- Lemma 2.39 (lem:scalar-crossing), the strict interval at position k in
a vertical fiber. Only the immediately adjacent sections bound the interval.
At k = 0 or k = p the respective endpoint condition is vacuous. -/
def InBand (h : Fin p → Point m → ℝ) (k : Fin (p + 1)) (x : Point m) (v : ℝ) : Prop :=
  (∀ i : Fin p, i.val + 1 = k.val → h i x < v) ∧ (∀ i : Fin p, i.val = k.val → v < h i x)

/-- Lemma 2.39 (lem:scalar-crossing), the open-interval cell over the base. -/
def stackBand (U : Set (Point m)) (h : Fin p → Point m → ℝ) (k : Fin (p + 1)) :
    Set (Point (m + 1)) :=
  {z | ∃ x ∈ U, ∃ v : ℝ, InBand h k x v ∧ z = concatenate x (singletonCoord v)}

/-- Lemma 2.39 (lem:scalar-crossing), compatibility of the section and strip
cells of a cylindrical decomposition with a given set. -/
def StackCompatible (U : Set (Point m)) (h : Fin p → Point m → ℝ)
    (A : Set (Point (m + 1))) : Prop :=
  (∀ i, stackSection U h i ⊆ A ∨ Disjoint (stackSection U h i) A) ∧
    (∀ k, stackBand U h k ⊆ A ∨ Disjoint (stackBand U h k) A)

#print axioms stackSection
#print axioms InBand
#print axioms stackBand
#print axioms StackCompatible
end DefinableGradient.ScalarCounts
