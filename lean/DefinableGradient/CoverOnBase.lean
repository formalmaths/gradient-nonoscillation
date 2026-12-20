module

public import DefinableGradient.CoverUniform
public import DefinableGradient.CoverCombine
public import DefinableGradient.CoverClosure

/-! # Handling the exceptional cylinders of a finite enumeration -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open OMinimal Minimum Formula
variable {m : ℕ} {S : OMinimal} {A : Set (Point (m + 1))}

/-- Lemma 2.37 (pre:cover). Apply a separate graph argument over a dense
open base, with an exceptional cylinder permitted for each height. -/
theorem by_sheets (hm : 0 < m) (hd : S.DefSet A)
    (hf : ∀ x, {t : ℝ | concatenate x (singletonCoord t) ∈ A}.Finite)
    (hbase : ∀ B : Set (Point m), S.DefSet B → interior B = ∅ →
      ProjectionPieces S (Nat.lt_succ_self m) {z | fstCoord m 1 z ∈ B})
    (hgraph : ∀ V : Set (Point m), S.DefSet V → IsOpen V →
      ∀ f : Point m → ℝ, S.DefScalar univ f → ContDiffOn ℝ 1 f V →
      ∃ B : Set (Point m), S.DefSet B ∧ interior B = ∅ ∧
        ProjectionPieces S (Nat.lt_succ_self m)
          ((fun x ↦ concatenate x (singletonCoord (f x))) ''
            {x ∈ V | concatenate x (singletonCoord (f x)) ∈ A ∧ x ∉ B})) :
    ProjectionPieces S (Nat.lt_succ_self m) A := by
  let D (x : Point m) := {t : ℝ | concatenate x (singletonCoord t) ∈ A}
  have hD : ScalarFamily S D :=
    ((first m 1).cat (coord (Fin.last m)).single).mem (Nat.succ_pos _) (Nat.succ_pos _) hd
  obtain ⟨V,N,f,hv,hdef,hsm,hcover⟩ := smooth_sheets hm hD hf 1
  have hex (i : Fin N) : ProjectionPieces S (Nat.lt_succ_self m)
      ((fun x ↦ concatenate x (singletonCoord (f i x))) ''
        {x ∈ V | concatenate x (singletonCoord (f i x)) ∈ A}) := by
    obtain ⟨B,hB,he,hp⟩ := hgraph V hv.defSet hv.op (f i) (hdef i) (by simpa using hsm i)
    apply (hp.union (hbase B hB he)).mono
    rintro _ ⟨x,⟨hx,hax⟩,rfl⟩
    by_cases h : x ∈ B
    · right
      exact show fstCoord m 1 (concatenate x (singletonCoord (f i x))) ∈ B by rwa [fstCoord_concat]
    · exact Or.inl ⟨x,⟨hx,hax,h⟩,rfl⟩
  have hvd : S.DefSet Vᶜ := (show Test S (fun x ↦ x ∈ V) from hv.defSet).neg
  have hve : interior Vᶜ = ∅ := by
    rw [interior_compl,show closure V = univ from univ_subset_iff.mp hv.dense,compl_univ]
  apply ((projections_iUnion hex).union (hbase _ hvd hve)).mono
  intro z hz
  let x := fstCoord m 1 z
  let t := z (Fin.last m)
  have he : concatenate x (singletonCoord t) = z := (splitHomeo m).apply_symm_apply z
  by_cases hx : x ∈ V
  · have ha : t ∈ D x := show concatenate x (singletonCoord t) ∈ A by rwa [he]
    obtain ⟨i,hi⟩ := hcover x hx t ha
    left
    refine mem_iUnion.mpr ⟨i, x,⟨hx,?_⟩,?_⟩
    · rwa [hi,he]
    · exact (congrArg (fun r ↦ concatenate x (singletonCoord r)) hi).trans he
  · exact Or.inr hx

#print axioms by_sheets

end DefinableGradient.Cover
