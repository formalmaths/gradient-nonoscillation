module

public import DefinableGradient.Definitions
import Mathlib.Analysis.Convex.Topology

/-! # Disjoint intervals in a finite union of convex subsets of the line -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover), alternative argument for height graphs on the line.
A finite union of intervals has a finite partition into convex components. -/
theorem finite_intervals {E : Set ℝ} (he : FiniteConvexUnion E) :
    ∃ P : Set (Set ℝ), P.Finite ∧ ⋃₀ P = E ∧ P.PairwiseDisjoint id ∧
      ∀ I ∈ P, I.Nonempty ∧ Convex ℝ I ∧ I ⊆ E := by
  classical
  let P := connectedComponentIn E '' E
  obtain ⟨T, hT, hc, heq⟩ := he
  have hs (A : Set ℝ) (hA : A ∈ T) : A ⊆ E := heq ▸ subset_sUnion_of_mem hA
  have hp : P.Finite := by
    let φ := fun A : Set ℝ ↦ if h : A.Nonempty then connectedComponentIn E h.some else ∅
    apply (hT.image φ).subset
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨A, ha, hxA⟩ := (show x ∈ ⋃₀ T by rwa [heq])
    have hn : A.Nonempty := ⟨x, hxA⟩
    refine ⟨A, ha, ?_⟩
    rw [show φ A = connectedComponentIn E hn.some from dite_eq_left hn]
    exact connectedComponentIn_eq
      ((hc A ha).isPreconnected.subset_connectedComponentIn hn.some_mem (hs A ha) hxA)
  refine ⟨P, hp, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · apply sUnion_subset_iff.mpr
      rintro _ ⟨x, _, rfl⟩
      exact connectedComponentIn_subset E x
    · intro x hx
      exact ⟨_, mem_image_of_mem _ hx, mem_connectedComponentIn hx⟩
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hxy
    apply disjoint_left.mpr
    intro z hx hy
    exact hxy ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨connectedComponentIn_nonempty_iff.mpr hx,
      isPreconnected_connectedComponentIn.convex, connectedComponentIn_subset E x⟩

/-- Lemma 2.37 (pre:cover). A partition on a subset and one on its
complement combine without introducing new pieces. -/
theorem join_intervals {E A : Set ℝ} {T : Set ℝ → Prop} (hs : A ⊆ E)
    (h : ∃ P : Set (Set ℝ), P.Finite ∧ ⋃₀ P = A ∧ P.PairwiseDisjoint id ∧ ∀ I ∈ P, T I)
    (h' : ∃ P : Set (Set ℝ), P.Finite ∧ ⋃₀ P = E \ A ∧ P.PairwiseDisjoint id ∧ ∀ I ∈ P, T I) :
    ∃ P : Set (Set ℝ), P.Finite ∧ ⋃₀ P = E ∧ P.PairwiseDisjoint id ∧ ∀ I ∈ P, T I := by
  obtain ⟨P, hp, he, hd, ht⟩ := h
  obtain ⟨Q, hq, he', hd', ht'⟩ := h'
  refine ⟨P ∪ Q, hp.union hq, ?_, hd.union hd' ?_, fun I hi ↦ hi.elim (ht I) (ht' I)⟩
  · rw [sUnion_union, he, he', union_sdiff_cancel hs]
  · intro I hi J hj _
    apply disjoint_left.mpr
    intro x hx hx'
    have h₁ : x ∈ A := he ▸ mem_sUnion_of_mem hx hi
    have h₂ : x ∈ E \ A := he' ▸ mem_sUnion_of_mem hx' hj
    exact h₂.2 h₁

/-- Lemma 2.37 (pre:cover). The finite exceptional set is partitioned
into singleton intervals. -/
theorem point_intervals {E : Set ℝ} {T : Set ℝ → Prop} (he : E.Finite)
    (h : ∀ x ∈ E, T {x}) :
    ∃ P : Set (Set ℝ), P.Finite ∧ ⋃₀ P = E ∧ P.PairwiseDisjoint id ∧ ∀ I ∈ P, T I := by
  refine ⟨(fun x ↦ {x}) '' E, he.image _, ?_, ?_, ?_⟩
  · ext x
    simp
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hxy
    exact disjoint_singleton.mpr (fun e ↦ hxy (by rw [e]))
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx

#print axioms finite_intervals
#print axioms join_intervals
#print axioms point_intervals
end DefinableGradient.Cover
