module

public import DefinableGradient.CoverVerticalSection
public import DefinableGradient.CoverClosure
public import DefinableGradient.CoverCombine
public import DefinableGradient.AmbientMetric
public import DefinableGradient.Frontier

/-! # Covering a vertical section away from the boundary of its base -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Cover
open OMinimal Minimum

/-- Lemma 2.37 (pre:cover). The base of the part of a graph lying
in A is definable by intersecting the graph with A and projecting. -/
theorem section_base_def {S : OMinimal} {m : ℕ} (hm : 0 < m)
    {A : Set (Point (m + 1))} (ha : S.DefSet A) {V : Set (Point m)} (hd : S.DefSet V)
    {f : Point m → ℝ} (hf : S.DefScalar univ f) :
    S.DefSet {x ∈ V | concatenate x (singletonCoord (f x)) ∈ A} := by
  let φ := fun x ↦ concatenate x (singletonCoord (f x))
  have hg : S.DefSet (φ '' V) := S.defMap_subset hm one_pos hf hd (subset_univ V)
  have ht : S.DefSet (φ '' V ∩ A) :=
    (show Test S (fun z ↦ z ∈ φ '' V) from hg).conj (show Test S (fun z ↦ z ∈ A) from ha)
  have he : {x ∈ V | φ x ∈ A} = fstCoord m 1 '' (φ '' V ∩ A) := by
    ext x
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨φ x, ⟨mem_image_of_mem _ hx, hy⟩, fstCoord_concat _ _⟩
    · rintro ⟨_, ⟨⟨z, hz, rfl⟩, hy⟩, rfl⟩
      rw [show fstCoord m 1 (φ z) = z from fstCoord_concat _ _]
      exact ⟨hz, hy⟩
  exact he.symm ▸ S.project ht

/-- Lemma 2.37 (pre:cover). Apply the base estimate on a finite family
dense in the interior. Relative continuity gives the remaining graph points
by closure. Only the definable frontier needs a separate argument. -/
theorem vertical_piece {S : OMinimal} {m : ℕ} (hm : 0 < m)
    {A : Set (Point (m + 1))} {K : ℝ} (hk : 0 ≤ K)
    (ha : S.DefSet A) (ht : ∀ z ∈ A, LocalVertical A K z)
    {V : Set (Point m)} (hd : S.DefSet V) (ho : IsOpen V)
    {f : Point m → ℝ} (hf : S.DefScalar univ f) (hc : ContinuousOn f V)
    (hw : ∀ D : Set (Point m), S.DefSet D → IsOpen D →
      ∃ T : Set (Set (Point m)), T.Finite ∧ (∀ W ∈ T, S.DefSet W ∧ W ⊆ D ∧ Whitney W) ∧
        D ⊆ closure (⋃₀ T)) :
    ∃ B : Set (Point m), S.DefSet B ∧ interior B = ∅ ∧
      ProjectionPieces S (Nat.lt_succ_self m) ((fun x ↦ concatenate x (singletonCoord (f x))) ''
        {x ∈ V | concatenate x (singletonCoord (f x)) ∈ A ∧ x ∉ B}) := by
  let φ := fun x ↦ concatenate x (singletonCoord (f x))
  let D := {x ∈ V | φ x ∈ A}
  have hD : S.DefSet D := section_base_def hm ha hd hf
  refine ⟨frontier D, OMinimal.frontier_def hD,
    Boundary.empty_frontier_interior S m D hD, ?_⟩
  obtain ⟨T, hT, hh, hdense⟩ := hw (interior D) (S.interior_def hD) isOpen_interior
  have hp (W : T) : ProjectionPieces S (Nat.lt_succ_self m) (φ '' W.val) := by
    obtain ⟨hdw, hwD, hw'⟩ := hh W.val W.property
    have hs := hwD.trans interior_subset
    have hv : W.val ⊆ V := fun _ h ↦ (hs h).1
    have hl : LocalBound W.val f K :=
      vertical_section ht (hc.mono hv) (fun _ h ↦ (hs h).2)
    exact section_projection S hdw hw'
      (S.defMap_subset hm one_pos hf hdw (subset_univ _)) hk hl
  let _ : Fintype T := hT.fintype
  have hp' : ProjectionPieces S (Nat.lt_succ_self m) (φ '' ⋃₀ T) := by
    rw [sUnion_eq_iUnion, image_iUnion]
    exact projections_iUnion hp
  have hφ : ContinuousOn φ V :=
    (splitHomeo m).continuous.comp_continuousOn (continuousOn_id.prodMk hc)
  apply hp'.closure.mono
  rintro _ ⟨x, ⟨hx, ha', hb⟩, rfl⟩
  have hi : x ∈ interior D := by
    by_contra h
    exact hb ⟨subset_closure (show x ∈ D from ⟨hx, ha'⟩), h⟩
  exact mem_closure_image (hφ.continuousAt (ho.mem_nhds hx)) (hdense hi)

#print axioms section_base_def
#print axioms vertical_piece
end DefinableGradient.Cover
