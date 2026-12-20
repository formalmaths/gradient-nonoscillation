module

public import DefinableGradient.ExteriorCutsFilter

/-! # Convexity of normal zeros outside a radial cut -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Exterior
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a b : Point C.m → ℝ} {l p c : ℝ} {D G : Set ℝ}

/-- Lemma 4.3 (lem:exterior, before eq:exterior-puncture).
Extend the positive width of 2.59 by one away from the chosen open
set. Continuity is required only on that set. -/
theorem no_return :
    ∃ O ∈ C.baseFamily, IsOpen O ∧ ∃ a ∈ C.widths, ContinuousOn a O ∧
    ∀ I ⊆ (C.𝓙 ∩ C.B ⁻¹' O) \ C.cut a 1, IsCompact I → Convex ℝ I →
      Convex ℝ {t ∈ I | C.n t = 0} := by
  classical
  obtain ⟨O,hs,ho,hd,σ,hσ,hO,hret⟩ := Barrier.no_return_original C.toNormal
  let a := fun y ↦ if y ∈ O then σ y else 1
  have he : EqOn a σ O := fun _ h ↦ ite_eq_left h
  refine ⟨O,⟨hs,hd,hO⟩,ho,a,⟨?_,?_⟩,hσ.2.1.congr he,?_⟩
  · intro y _
    unfold a
    split
    · exact hσ.2.2 _ (by assumption)
    · exact zero_lt_one
  · have aux {m : ℕ} (hm : m = 0) {U : Set (Point m)} (f : Point m → Point 1) :
        C.S.DefMap U f := by
      subst m
      exact RankAux.point_def _ _ _
    rcases Nat.eq_zero_or_pos C.m with hm|hm
    · exact aux hm (singletonCoord ∘ a)
    have h := (ScalarCounts.value_test (Nat.succ_pos _) hσ.1 (first C.m 1)
      (second C.m 1 0)).disj (((first C.m 1).mem (Nat.succ_pos _) hm
        (C.S.difference C.base.2 hd)).conj ((second C.m 1 0).eq (Formula.const 1) C.S))
    apply scalar_of_test
    apply iff_test h
    intro z
    constructor
    · rintro (⟨hx,h⟩|⟨hx,h⟩)
      · exact ⟨hs hx,h.trans (he hx).symm⟩
      · exact ⟨hx.1,h.trans (ite_eq_right hx.2).symm⟩
    · rintro ⟨hx,h⟩
      by_cases hv : fstCoord C.m 1 z ∈ O
      · exact Or.inl ⟨hv,h.trans (he hv)⟩
      · exact Or.inr ⟨⟨hx,hv⟩,h.trans (ite_eq_right hv)⟩
  · intro I hi hc hv
    refine hret I (hi.trans sdiff_subset) hc hv ?_
    intro t ht
    have h := hi ht
    have hn : C.ρ t < 1 * a (C.B t) := lt_of_not_ge (fun h' ↦ h.2 ⟨h.1.1,h'⟩)
    rwa [(C.radii.2.2 _ h.1.1).2,one_mul,he h.1.2] at hn

#print axioms no_return

end DefinableGradient.Excursions.Exterior
