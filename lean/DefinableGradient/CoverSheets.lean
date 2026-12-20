module

public import DefinableGradient.CoverCurves
public import DefinableGradient.CoverDecomposition
public import DefinableGradient.CoverDescent

/-! # Projection estimates for regular cells and thin sets -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open OMinimal Formula Minimum
variable {n m : ℕ} {S : OMinimal} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover), the codimension-one bound for the integer
coordinate dimension, extracted from empty interior in the ambient space. -/
theorem dim_of_empty {A : Set (Point (m + 1))} (h : interior A = ∅) :
    dimension A ≤ (m : EReal) := by
  have hh := Boundary.small_of_interior _ h
  apply sSup_le
  rintro _ ⟨k,i,rfl,hi⟩
  have hk : (k : EReal) ≤ dimension A := le_sSup ⟨k,i,rfl,hi⟩
  have hlt : k < m + 1 := by exact_mod_cast hk.trans_lt hh
  exact_mod_cast Nat.le_of_lt_succ hlt

/-- Lemma 2.37 (pre:cover), inverse projection bounds on each rotated cell.
They hold on the entire cell, including cells with fewer than j band coordinates. -/
theorem cell_piece {T : Set (Point n)} {j r : ℕ} (hj : j < n)
    (R : Point n ≃ₗᵢ[ℝ] Point n) (hc : Cell T r)
    (hs : R.symm '' T ⊆ E) (he : dimension E ≤ (j : EReal)) :
    ∃ (U : Point n ≃ₗᵢ[ℝ] Point n) (L : ℝ), 0 ≤ L ∧
      ∀ x ∈ R.symm '' T, ∀ y ∈ R.symm '' T,
        ‖x - y‖ ≤ L * ‖toLp 2 (fun i : Fin j ↦ (U (x - y)) (i.castLE hj.le))‖ := by
  have hr := hc.rank_bound R (fun x hx ↦ hs ⟨R x,hx,R.symm_apply_apply x⟩) he
  obtain ⟨F,K,hF,hK,hb⟩ := hc.bounds
  obtain ⟨P,L,hL,hp⟩ := prefix_projection hj (hF.trans hr) hK hb
  refine ⟨R.trans P,L,hL,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have h := hp x hx y hy
  rw [← map_sub,P.norm_map] at h
  rw [← map_sub,R.symm.norm_map, LinearIsometryEquiv.trans_apply, R.apply_symm_apply]
  exact h

/-- Lemma 2.37 (pre:cover). A finite family of rotated cells in the
original set yields a finite family of pieces for the descent step. -/
theorem projection_cells {j : ℕ} (hj : j < n) (he : dimension E ≤ (j : EReal))
    {P : Set ((Point n ≃ₗᵢ[ℝ] Point n) × Set (Point n))} (hp : P.Finite)
    (hc : ∀ q ∈ P, S.DefSet q.2 ∧ q.1.symm '' q.2 ⊆ E ∧ ∃ r, Cell q.2 r) :
    ProjectionPieces S hj (⋃ q ∈ P, q.1.symm '' q.2) := by
  let A := fun q : (Point n ≃ₗᵢ[ℝ] Point n) × Set (Point n) ↦ q.1.symm '' q.2
  refine ⟨A '' P,hp.image _,?_,?_⟩
  · intro x hx
    obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨A q,mem_image_of_mem A hq,hx⟩
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨hd,hs,r,hr⟩ := hc q hq
    exact ⟨rotate_defSet hd _, cell_piece hj q.1 hr hs he⟩

/-- Lemma 2.37 (pre:cover). In all dimensions the part outside an
exceptional cylinder has finite vertical fibers. -/
theorem thin_part {A : Set (Point (m + 1))} (hm : 0 < m) (hd : S.DefSet A)
    (hi : interior A = ∅) :
    ∃ (B : Set (Point m)) (T : Set (Point (m + 1))),
      S.DefSet B ∧ interior B = ∅ ∧ S.DefSet T ∧ T ⊆ A ∧
      (∀ u, {t : ℝ | concatenate u (singletonCoord t) ∈ T}.Finite) ∧
      A ⊆ T ∪ {z | fstCoord m 1 z ∈ B} := by
  obtain ⟨B,hB,hiB,hf⟩ := vertical_exceptional hd hi
  let C := {z : Point (m + 1) | fstCoord m 1 z ∈ B}
  have hdC : S.DefSet C := (first m 1).mem (Nat.succ_pos _) hm hB
  refine ⟨B,A \ C,hB,hiB,S.difference hd hdC,sdiff_subset,?_,?_⟩
  · intro u
    by_cases hu : u ∈ B
    · apply finite_empty.subset
      intro t ht
      exact (ht.2 (show fstCoord m 1 (concatenate u (singletonCoord t)) ∈ B by
        rwa [fstCoord_concat])).elim
    · exact (hf u hu).subset fun _ h ↦ h.1
  · intro z hz
    by_cases h : z ∈ C
    · exact Or.inr h
    · exact Or.inl ⟨hz,h⟩

#print axioms dim_of_empty
#print axioms cell_piece
#print axioms projection_cells
#print axioms thin_part

end DefinableGradient.Cover
