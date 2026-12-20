module

public import DefinableGradient.CapHessPartition

/-! # Open interiors and complete-family selection -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Boundary
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp Levels.BandCells Cover ScalarCounts
variable {S : OMinimal} {n : ℕ+} {O : Set (Point n)} {E : Point n → Set ℝ}
local notation "m" => n.val

/-- Lemma 5.16 (lem:cap-hessian, eq:cap-finite-fibers).
The open interiors of the finite definable partition miss a set
of dimension below n. Completeness retains one of those interiors. -/
theorem retained {U : Set (Point n)} {𝓣} (ht : CompleteOpenFamily S U 𝓣)
    (ho : IsOpen O) (hm : O ∈ 𝓣) {F : Set (Set (Point n))}
    (hf : F.Finite) (hp : IsPartition O F) (hd : ∀ W ∈ F, S.DefSet W) :
    dimension (O \ ⋃ W ∈ F, interior W) < (m : EReal) ∧
    ∃ W ∈ F, interior W ∈ 𝓣 := by
  have : Finite F := hf.to_subtype
  have hO := ht.members _ hm
  let A := fun W : F ↦ W.val \ interior W.val
  have hA (W : F) : S.DefSet (A W) :=
    S.difference (hd _ W.property) (S.interior_def (hd _ W.property))
  have hs (W : F) : dimension (A W) < (m : EReal) := dimension_diff_interior_lt W.val
  have hh := Unary.discard_exceptions ho Subset.rfl ho hO.2
    (DefinableGradient.Boundary.small_of_interior _ (by simp)) A hA hs
  let T := O \ ⋃ W : F, closure (A W)
  have hcov (y) (hy : y ∈ T) : ∃ W : F, y ∈ interior W.val := by
    obtain ⟨W,⟨hw,hy'⟩,_⟩ := hp.2 y hy.1
    refine ⟨⟨W,hw⟩,?_⟩
    by_contra hn
    exact hy.2 (mem_iUnion.mpr ⟨⟨W,hw⟩,subset_closure ⟨hy',hn⟩⟩)
  have hsub : O \ ⋃ W ∈ F, interior W ⊆ O \ T := by
    rintro y ⟨hy,hn⟩
    refine ⟨hy,fun h ↦ ?_⟩
    obtain ⟨W,hW⟩ := hcov y h
    exact hn (mem_iUnion₂.mpr ⟨_,W.property,hW⟩)
  have hd' := DefinableGradient.Boundary.small_of_interior _
    (subset_empty_iff.mp ((interior_mono hsub).trans_eq
      (DefinableGradient.Boundary.small_interior _ hh.2)))
  have hT : T ∈ 𝓣 := by
    refine (ht.choice T (hh.1.sub.trans hO.1) hh.1.defSet).resolve_right fun h ↦ ?_
    have he : O ∩ (U \ T) = O \ T := by
      ext y
      exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hO.1 h.1,h.2⟩⟩
    have h' := ht.inter_mem hm h
    rw [he] at h'
    exact hh.2.ne (ht.full _ h')
  obtain ⟨W,hw⟩ := Rows.finite_case ht hT (A := fun W : F ↦ interior W.val)
    (fun W ↦ interior_subset.trans ((hp.1 _ W.property).1.trans hO.1))
    (fun W ↦ S.interior_def (hd _ W.property)) hcov
  exact ⟨hd',W.val,W.property,hw⟩

#print axioms retained

end DefinableGradient.Cap.Boundary
