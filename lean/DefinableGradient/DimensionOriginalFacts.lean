module

public import DefinableGradient.DimensionOriginalCover

/-! # Frontier and closure dimensions by projection -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Boundary
open OMinimal Time Blocks

/-- Lemma 2.30 (lem:complete). The two-set instance of the dimension
theorem applied to E and its complement rules out an open subset of
their frontier, including in dimension zero. -/
theorem frontier_thin {S : OMinimal} {m : ℕ} {E : Set (Point m)} (he : S.DefSet E) :
    interior (frontier E) = ∅ := by
  let A : Bool → Set (Point m) := fun b ↦ if b then E else Eᶜ
  have hd : ∀ b, S.DefSet (A b) := by
    rintro (_|_)
    · exact S.complement he
    · exact he
  by_contra hn
  obtain ⟨i, x, hx, hi⟩ := full_in_cover S m A hd _ isOpen_interior
    (ne_empty_iff_nonempty.mp hn) (by
      intro y _
      by_cases hy : y ∈ E
      · exact ⟨true, hy⟩
      · exact ⟨false, hy⟩)
  have hc : x ∈ (frontier E)ᶜ := by
    rw [compl_frontier_eq_union_interior]
    cases i
    · exact Or.inr hi
    · exact Or.inl hi
  exact hc (interior_subset hx)

/-- Lemma 2.30 (lem:complete). The o-minimal
dimension theorem in the two forms invoked by the manuscript. An open
set detected by a coordinate projection of the closure lies in the
closure of the projection. Its frontier has smaller dimension there. -/
theorem dimension_original : FrontierDimensionStatement := by
  intro S m E he
  refine ⟨small_of_interior _ (frontier_thin he), le_antisymm ?_ ?_⟩
  · refine sSup_le ?_
    rintro _ ⟨k, i, rfl, h⟩
    let π := fun x : Point m ↦ (WithLp.toLp 2 fun j ↦ x (i j) : Point k)
    have hc : Continuous π := by unfold π; fun_prop
    have hsub : interior (π '' closure E) ⊆ closure (π '' E) :=
      interior_subset.trans (image_closure_subset_closure_image hc)
    have ht := frontier_thin (coord_def S he i)
    have hh := h.mono (dense_interior isOpen_interior hsub ht)
    exact le_sSup ⟨k, i, rfl, closure_nonempty_iff.mp hh⟩
  · refine sSup_le ?_
    rintro _ ⟨k, i, rfl, h⟩
    exact le_sSup ⟨k, i, rfl, h.mono (interior_mono (image_mono subset_closure))⟩

#print axioms frontier_thin
#print axioms dimension_original

end DefinableGradient.Boundary
