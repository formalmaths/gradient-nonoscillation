module

public import DefinableGradient.BandCellsArrays

/-! # Retaining exactly the cells with a full-dimensional parameter slice -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks
variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}
  {T : Set (Point p)} {U : Set (Point m)} {V : Set (Point (p.val + m.val))}

/-- Lemma 3.24 (lem:band-cells, it:parameter-cover, it:parameter-open).
Return to pairs and retain exactly the cells having some full-dimensional
slice. The graph or interval coordinate pattern gives openness for every
slice of a retained cell, including the empty slices. -/
theorem retain_cells {G : Set (Set (Point (p.val + m.val)))} (ho : IsOpen U) (hu : S.DefSet U)
    (hG : G.Finite) (hp : IsPartition (joint '' (T ×ˢ U)) G)
    (hg : ∀ V ∈ G, S.DefSet V ∧ Cylinder S V) :
    ∃ F : Set (Set (Point p × Point m)), F.Finite ∧ F.Pairwise Disjoint ∧
      (∀ t ∈ T, dimension (U \ ⋃ W ∈ F, slice U W t) < (m.val : EReal)) ∧
      ∀ W ∈ F, W ⊆ T ×ˢ U ∧ joint '' W ∈ G ∧ ∀ t, IsOpen (slice U W t) := by
  let J := joint (m := p.val) (k := m.val)
  have hleft (z) : unpack p m (J z) = z := (unpack p m).apply_symm_apply z
  have hright (x) : J (unpack p m x) = x := (unpack p m).symm_apply_apply x
  let C := (fun V ↦ J ⁻¹' V) '' G
  have hC : C.Finite := hG.image _
  have hmem (W) (hw : W ∈ C) : J '' W ∈ G := by
    obtain ⟨V,hv,rfl⟩ := hw
    rwa [image_preimage_eq V (show Function.Surjective J from fun x ↦ ⟨_,hright x⟩)]
  have hsub (W) (hw : W ∈ C) : W ⊆ T ×ˢ U := by
    intro z hz
    obtain ⟨w,hwt,he⟩ := (hp.1 _ (hmem W hw)).1 (mem_image_of_mem J hz)
    exact (show w = z from Function.LeftInverse.injective hleft he) ▸ hwt
  have hcov : T ×ˢ U ⊆ ⋃₀ C := by
    intro z hz
    obtain ⟨V,⟨hv,hz⟩,_⟩ := hp.2 (J z) (mem_image_of_mem _ hz)
    exact ⟨J ⁻¹' V,mem_image_of_mem _ hv,hz⟩
  have hd (W) (hw : W ∈ C) := (hg _ (hmem W hw)).1
  have hs : full T U C ⊆ C := fun _ h ↦ h.1
  refine ⟨full T U C,hC.subset hs,?_,discard ho hu hC hd hcov,?_⟩
  · intro W hw B hb hne
    apply disjoint_left.mpr
    intro z hz hzb
    obtain ⟨V,_,hv⟩ := hp.2 (J z) (mem_image_of_mem _ (hsub _ (hs hw) hz))
    have eq : J '' W = J '' B :=
      (hv _ ⟨hmem W (hs hw),mem_image_of_mem _ hz⟩).trans
        (hv _ ⟨hmem B (hs hb),mem_image_of_mem _ hzb⟩).symm
    exact hne (Set.image_injective.mpr (Function.LeftInverse.injective hleft) eq)
  · intro W hw
    have hW := hmem W (hs hw)
    refine ⟨hsub W (hs hw),hW,?_⟩
    have he (t) : slice U W t = fiberAt t (J '' W) := by
      ext y
      constructor
      · exact fun hy ↦ mem_image_of_mem J hy.2
      · rintro ⟨z,hz,he⟩
        have : z = (t,y) := Function.LeftInverse.injective hleft he
        subst z
        exact ⟨(hsub _ (hs hw) hz).2,hz⟩
    rcases fiber_shape (p := p.val) (m := m.val) (hg _ hW).2 with hop|hi
    · exact fun t ↦ (he t).symm ▸ hop t
    · obtain ⟨t,_,ht⟩ := hw.2
      rw [he t] at ht
      exact ((Boundary.small_of_interior _ (hi t)).ne ht).elim

#print axioms retain_cells

end DefinableGradient.Levels.BandCells
