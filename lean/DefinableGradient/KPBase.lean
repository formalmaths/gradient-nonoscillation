module

public import DefinableGradient.KPCells

/-! # The zero-dimensional fibers of Kurdyka–Parusiński Proposition 1.4 -/

@[expose] public section
noncomputable section
open Set
open scoped NNReal

namespace DefinableGradient.KP
open Minimum

/-- Lemma 2.37 (pre:cover), KP Proposition 1.4 in ambient dimension zero.
Partition by the membership patterns of the given sets. The same indices work
for all parameters. Each fiber is empty or the entire zero-dimensional space. -/
theorem proposition14_zero :
    ∃ C : ℝ≥0, ∀ (S : OMinimal) (p k : ℕ)
      (A : Fin k → Set (Point (0 + p))), (∀ l, S.DefSet (A l)) →
      ∃ (q : ℕ) (B : Fin q → Set (Point (0 + p))) (R : Fin q → Point 0 ≃ₗᵢ[ℝ] Point 0),
        (∀ i, S.DefSet (B i)) ∧ Pairwise (fun i l ↦ Disjoint (B i) (B l)) ∧
        (∀ t : Point p, ∀ i, fiber 0 p (B i) t = ∅ ∨ ∃ r, Standard C (R i '' fiber 0 p (B i) t) r) ∧
        (∀ t : Point p, Stratifies (fun i ↦ fiber 0 p (B i) t)) ∧
        ∀ l, ∃ J : Set (Fin q), ∀ t : Point p, fiber 0 p (A l) t = ⋃ i ∈ J, fiber 0 p (B i) t := by
  classical
  refine ⟨1, ?_⟩
  intro S p k A hA
  let q := Fintype.card (Set (Fin k))
  let P : Fin q ≃ Set (Fin k) := (Fintype.equivFin _).symm
  let B (i : Fin q) := {z : Point (0 + p) | ∀ l, z ∈ A l ↔ l ∈ P i}
  have hcov (z : Point (0 + p)) : ∃ i, z ∈ B i := by
    obtain ⟨i, hi⟩ := P.surjective {l | z ∈ A l}
    refine ⟨i, fun l ↦ ?_⟩
    rw [hi]
    rfl
  have hpoint {T : Set (Point 0)} (h : T.Nonempty) : T = univ := by
    obtain ⟨x, hx⟩ := h
    exact eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
  refine ⟨q, B, fun _ ↦ LinearIsometryEquiv.refl ℝ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Test.all (fun l z ↦ z ∈ A l ↔ l ∈ P i)
    intro l
    have hl : Test S (fun z ↦ z ∈ A l) := hA l
    by_cases h : l ∈ P i
    · simpa only [h, iff_true] using hl
    · simpa only [h, iff_false] using hl.neg
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact hij (P.injective (Set.ext fun l ↦ (hi l).symm.trans (hj l)))
  · intro t i
    rcases (fiber 0 p (B i) t).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    refine Or.inr ⟨0, ?_⟩
    rw [hpoint (h.image (LinearIsometryEquiv.refl ℝ (Point 0)))]
    exact Standard.point
  · intro t
    refine ⟨fun x ↦ hcov (concatenate x t), ?_, ?_⟩
    · intro i hi
      rw [hpoint hi]
      constructor
      · refine ⟨0, le_rfl, fun x _ ↦ ⟨OpenPartialHomeomorph.refl (Point 0), mem_univ _,
          contDiffOn_id, contDiffOn_id, ?_⟩⟩
        exact fun _ _ ↦ ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ mem_univ _⟩
      · rw [closure_univ, sdiff_self, dimension_empty, dimension_point]
        exact EReal.bot_lt_zero
    · intro i j
      dsimp only
      rcases (fiber 0 p (B j) t).eq_empty_or_nonempty with h | h
      · exact Or.inl (by rw [h, closure_empty]; exact Set.disjoint_empty _)
      · exact Or.inr (by rw [hpoint h, closure_univ]; exact subset_univ _)
  · intro l
    refine ⟨{i | l ∈ P i}, fun t ↦ ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcov (concatenate x t)
      exact mem_iUnion₂.mpr ⟨i, (hi l).mp hx, hi⟩
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact ((show concatenate x t ∈ B i from hxi) l).mpr hi

#print axioms proposition14_zero

end DefinableGradient.KP
