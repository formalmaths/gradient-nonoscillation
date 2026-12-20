module

public import DefinableGradient.BandCellsSlices

/-! # Discarding the cells of smaller fiber dimension -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}

/-- Lemma 3.24 (lem:band-cells, it:parameter-open), discard the cells
whose slices never have dimension m. Apply finite union of lower-dimensional
definable sets separately for each t, retaining all t in T. -/
theorem discard {T : Set (Point p)} {U : Set (Point m)} {F : Set (Set (Point p × Point m))}
    (ho : IsOpen U) (hu : S.DefSet U) (hf : F.Finite)
    (hd : ∀ W ∈ F, S.DefSet (joint '' W)) (hc : T ×ˢ U ⊆ ⋃₀ F)
    (t) (ht : t ∈ T) :
    dimension (U \ ⋃ W ∈ full T U F, slice U W t) < (m.val : EReal) := by
  let D := F \ full T U F
  have : Finite D := (hf.subset (show D ⊆ F from sdiff_subset)).to_subtype
  let E := fun W : D ↦ slice U W.val t
  have he (W : D) : S.DefSet (E W) := slice_def hu (hd _ W.property.1) t
  have hs (W : D) : dimension (E W) < (m.val : EReal) := by
    have hl : dimension (E W) ≤ (m.val : EReal) := by
      apply sSup_le
      rintro _ ⟨r,i,rfl,_⟩
      have hi := Fintype.card_le_of_embedding i
      rw [Fintype.card_fin,Fintype.card_fin] at hi
      exact_mod_cast hi
    exact lt_of_le_of_ne hl fun h ↦ W.property.2 ⟨W.property.1,t,ht,h⟩
  have h0 : dimension (U \ U) < (m.val : EReal) :=
    Boundary.small_of_interior _ (by simp)
  have hh := (Unary.discard_exceptions ho Subset.rfl ho hu h0 E he hs).2
  apply Boundary.small_of_interior
  have hi : U \ ⋃ W ∈ full T U F, slice U W t ⊆ U \ (U \ ⋃ i, closure (E i)) := by
    rintro y ⟨hy,hn⟩
    obtain ⟨W,hw,hw'⟩ := hc (show (t,y) ∈ T ×ˢ U from ⟨ht,hy⟩)
    have hW : W ∈ D := ⟨hw,fun ha ↦ hn (mem_iUnion₂.mpr ⟨W,ha,hy,hw'⟩)⟩
    exact ⟨hy,fun h ↦ h.2 (mem_iUnion.mpr ⟨⟨W,hW⟩,subset_closure ⟨hy,hw'⟩⟩)⟩
  exact subset_empty_iff.mp ((interior_mono hi).trans_eq (Boundary.small_interior _ hh))

#print axioms discard

end DefinableGradient.Levels.BandCells
