module

public import DefinableGradient.CapRangeRuns

/-! # Even section indices and odd band indices -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Components
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open ScalarCounts WithLp
variable {q l : ℕ} {R : Finset ℕ}

/-- Lemma 5.2 (lem:cap-components, before eq:cap-runs). Double the
one-based graph indices. A band after graph k receives the code 2k+1. -/
theorem codes (A : Set (Fin q)) (B : Set (Fin (q + 1)))
    (hb : ∀ k ∈ B, 0 < k.val ∧ k.val < q) :
    ∃ R : Finset ℕ, (∀ n ∈ R, 2 ≤ n ∧ n ≤ 2 * q) ∧
      (∀ i : Fin q, 2 * (i.val + 1) ∈ R ↔ i ∈ A) ∧
      (∀ k : Fin (q + 1), 2 * k.val + 1 ∈ R ↔ k ∈ B) := by
  classical
  let f := fun i : Fin q ↦ 2 * (i.val + 1)
  let g := fun k : Fin (q + 1) ↦ 2 * k.val + 1
  let S := (Set.toFinite A).toFinset.image f
  let T := (Set.toFinite B).toFinset.image g
  have hs (n : ℕ) : n ∈ S ↔ ∃ i ∈ A, f i = n := by simp [S]
  have ht (n : ℕ) : n ∈ T ↔ ∃ k ∈ B, g k = n := by simp [T]
  refine ⟨S ∪ T,?_,?_,?_⟩
  · intro n hn
    rw [Finset.mem_union,hs,ht] at hn
    rcases hn with ⟨i,_,rfl⟩ | ⟨k,hk,rfl⟩
    · dsimp [f]; omega
    · have := hb k hk
      dsimp [g]; omega
  · intro i
    rw [Finset.mem_union,hs,ht]
    refine ⟨?_,fun h ↦ Or.inl ⟨i,h,rfl⟩⟩
    rintro (⟨j,hj,he⟩|⟨j,_,he⟩)
    · dsimp [f] at he
      exact (show j = i from Fin.ext (by omega)) ▸ hj
    · dsimp [g] at he
      omega
  · intro k
    rw [Finset.mem_union,hs,ht]
    refine ⟨?_,fun h ↦ Or.inr ⟨k,h,rfl⟩⟩
    rintro (⟨j,_,he⟩|⟨j,hj,he⟩)
    · dsimp [f] at he
      omega
    · dsimp [g] at he
      exact (show j = k from Fin.ext (by omega)) ▸ hj

/-- Lemma 5.2 (lem:cap-components, eq:cap-cells). Locate t at a graph or
a band. The integer code records its two strict comparisons with each
graph, and membership in R records attainment. -/
theorem locate {m : ℕ} {h : Fin q → Point m → ℝ} {x : Point m} {E : Set ℝ}
    (ho : StrictMono (fun i ↦ h i x))
    (ha : ∀ i, h i x ∈ E ↔ 2 * (i.val + 1) ∈ R)
    (hb : ∀ k t, InBand h k x t → (t ∈ E ↔ 2 * k.val + 1 ∈ R)) (t : ℝ) :
    ∃ n : ℕ, (t ∈ E ↔ n ∈ R) ∧ ∀ i,
      (t < h i x ↔ n < 2 * (i.val + 1)) ∧ (h i x < t ↔ 2 * (i.val + 1) < n) := by
  rcases section_or_cut x t ho with ⟨j,rfl⟩|⟨k,hl,hr⟩
  · refine ⟨_,ha j,fun i ↦ ?_⟩
    have h₁ : h j x < h i x ↔ j < i := ho.lt_iff_lt
    have h₂ : h i x < h j x ↔ i < j := ho.lt_iff_lt
    rw [h₁,h₂]
    omega
  refine ⟨_,hb k t ⟨fun i h ↦ hl i (by omega),fun i h ↦ hr i h.ge⟩,fun i ↦ ?_⟩
  rcases lt_or_ge i.val k.val with h | h
  · have ht := hl i h
    exact ⟨iff_of_false ht.not_gt (by omega),iff_of_true ht (by omega)⟩
  · have ht := hr i h
    exact ⟨iff_of_true ht (by omega),iff_of_false ht.not_gt (by omega)⟩

#print axioms codes
#print axioms locate

end DefinableGradient.Bands.Components
