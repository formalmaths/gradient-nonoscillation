module
import Mathlib.Topology.Baire.CompleteMetrizable

public import DefinableGradient.CoverBands

/-! # Combining finite families that cover up to closure -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

variable {m : ℕ} {S : OMinimal} {D : Set (Point m)} {P Q : Set (Point m) → Prop}
    {ι : Type} [Finite ι]

/-- Lemma 2.37 (pre:cover), finite indexing of a dense cover. -/
theorem DensePieces.of_finite {A : ι → Set (Point m)}
    (h : ∀ i, A i ⊆ D ∧ P (A i)) (hc : D ⊆ closure (⋃ i, A i)) : DensePieces P D := by
  refine ⟨range A, finite_range _, ?_, by rwa [sUnion_range]⟩
  rintro _ ⟨i,rfl⟩
  exact h i

/-- Lemma 2.37 (pre:cover), a finite refinement preserves density. -/
theorem DensePieces.bind (hp : DensePieces P D)
    (hq : ∀ W, W ⊆ D → P W → DensePieces Q W) : DensePieces Q D := by
  obtain ⟨T,ht,h,hd⟩ := hp
  have hr (W : T) := hq W.val (h W.val W.property).1 (h W.val W.property).2
  unfold DensePieces at hr
  choose A ha hb hc using hr
  let _ := ht.to_subtype
  refine ⟨⋃ W, A W, finite_iUnion ha, ?_, hd.trans (closure_minimal ?_ isClosed_closure)⟩
  · intro F hF
    obtain ⟨W,hw⟩ := mem_iUnion.mp hF
    exact ⟨(hb W F hw).1.trans (h _ W.property).1,(hb W F hw).2⟩
  · rintro x ⟨W,hW,hx⟩
    exact closure_mono (sUnion_mono (subset_iUnion A ⟨W,hW⟩)) (hc ⟨W,hW⟩ hx)

/-- Lemma 2.37 (pre:cover), avoid the frontiers of finitely many definable tests. -/
theorem dense_interiors {D : ι → Set (Point m)} (hd : ∀ i, S.DefSet (D i)) :
    Dense {x | ∀ i, x ∈ D i → x ∈ interior (D i)} := by
  have h : Dense (⋂ i, (frontier (D i))ᶜ) :=
    dense_iInter_of_isOpen (fun _ ↦ isClosed_frontier.isOpen_compl)
      (fun i ↦ interior_eq_empty_iff_dense_compl.mp
        (Boundary.empty_frontier_interior S m _ (hd i)))
  exact h.mono fun _ hx i hi ↦ (mem_interior_iff_notMem_frontier hi).mpr (mem_iInter.mp hx i)

/-- Lemma 2.37 (pre:cover), taking interiors loses no open subset. -/
theorem interior_cover {A : ι → Set (Point m)} (ho : IsOpen D)
    (hd : ∀ i, S.DefSet (A i)) (hs : ∀ i, A i ⊆ D) (hc : ∀ x ∈ D, ∃ i, x ∈ A i) :
    DensePieces (fun W ↦ ∃ i, W = interior (A i)) D := by
  apply DensePieces.of_finite (A := fun i ↦ interior (A i))
    (fun i ↦ ⟨interior_subset.trans (hs i),i,rfl⟩)
  intro x hx
  apply mem_closure_iff.mpr
  intro U hu hxu
  obtain ⟨y,hy,hyu,hyd⟩ := (dense_interiors hd).exists_mem_open (hu.inter ho) ⟨x,hxu,hx⟩
  obtain ⟨i,hiy⟩ := hc y hyd
  exact ⟨y,hyu,mem_iUnion.mpr ⟨i,hy i hiy⟩⟩

#print axioms DensePieces.of_finite
#print axioms DensePieces.bind
#print axioms dense_interiors
#print axioms interior_cover

end DefinableGradient.Cover
