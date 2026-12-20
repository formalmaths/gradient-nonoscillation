module

public import DefinableGradient.CoverClosure
public import DefinableGradient.BlockRotateRank

/-! # Combining finite projection covers -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover), transport a finite family by an orthogonal
transformation. Precompose each witnessing coordinate change with its inverse. -/
theorem ProjectionPieces.rotate {S : OMinimal} {n j : ℕ} {hj : j < n}
    {E : Set (Point n)} (hp : ProjectionPieces S hj E) (R : Point n ≃ₗᵢ[ℝ] Point n) :
    ProjectionPieces S hj (R '' E) := by
  obtain ⟨P,hP,hc,hw⟩ := hp
  refine ⟨(fun W ↦ R '' W) '' P,hP.image _,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨W,hW,htW⟩ := hc t ht
    exact ⟨R '' W,⟨W,hW,rfl⟩,mem_image_of_mem R htW⟩
  rintro _ ⟨W,hW,rfl⟩
  obtain ⟨hd,U,L,hL,hl⟩ := hw W hW
  refine ⟨rotate_defSet hd R,R.symm.trans U,L,hL,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [← map_sub, R.norm_map]
  simpa only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    using hl x hx y hy

/-- Lemma 2.37 (pre:cover), combine finitely many finite covers. -/
theorem projections_iUnion {ι : Type} [Finite ι] {S : OMinimal} {n j : ℕ} {hj : j < n}
    {A : ι → Set (Point n)} (hp : ∀ i, ProjectionPieces S hj (A i)) :
    ProjectionPieces S hj (⋃ i, A i) := by
  unfold ProjectionPieces at hp
  choose P hP hc hw using hp
  refine ⟨⋃ i, P i, finite_iUnion hP, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    obtain ⟨W,hW,htW⟩ := hc i t hi
    exact ⟨W,mem_iUnion.mpr ⟨i,hW⟩,htW⟩
  · intro W hW
    obtain ⟨i, hi⟩ := mem_iUnion.mp hW
    exact hw i W hi

#print axioms ProjectionPieces.rotate
#print axioms projections_iUnion

end DefinableGradient.Cover
