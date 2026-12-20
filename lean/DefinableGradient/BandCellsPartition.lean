module

public import DefinableGradient.WorkPrimitiveUniform
public import DefinableGradient.ScalarCylinders
public import DefinableGradient.BandCellsRestriction
public import DefinableGradient.Blocks

/-! # Finite partitions for simultaneous cylindrical refinement -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open Blocks

/-- Lemma 3.24 (lem:band-cells). Partition by all nonempty fibers of a
finite-valued map on the given domain, including the empty domain. -/
theorem finite_parts {X ι : Type} [Finite ι] (D : Set X) (c : X → ι) :
    ∃ F : Set (Set X), F.Finite ∧ IsPartition D F ∧
      ∀ V ∈ F, ∃ i, V = {x ∈ D | c x = i} := by
  let V := fun i ↦ {x ∈ D | c x = i}
  let F := V '' {i | (V i).Nonempty}
  refine ⟨F,(Set.toFinite _).image _,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨fun _ h ↦ h.1,hi⟩
  · intro x hx
    have hv : x ∈ V (c x) := ⟨hx,rfl⟩
    refine ⟨V (c x),⟨⟨_,⟨x,hv⟩,rfl⟩,hv⟩,?_⟩
    rintro _ ⟨⟨i,_,rfl⟩,hi⟩
    exact congrArg V hi.2.symm
  · rintro _ ⟨i,_,rfl⟩
    exact ⟨i,rfl⟩

/-- Lemma 3.24 (lem:band-cells). Union of the finite partitions over
the base cells. The data property is inherited from the unique parent. -/
theorem refine_parts {X : Type} {D : Set X} {F : Set (Set X)}
    (hF : F.Finite) (hp : IsPartition D F) (Q : Set X → Prop)
    (h : ∀ V ∈ F, ∃ G : Set (Set X), G.Finite ∧ IsPartition V G ∧ ∀ W ∈ G, Q W) :
    ∃ C : Set (Set X), C.Finite ∧ IsPartition D C ∧ ∀ W ∈ C, Q W := by
  classical
  have : Finite F := hF.to_subtype
  choose G hf hg hq using fun V : F ↦ h V V.property
  refine ⟨⋃ V : F, G V,finite_iUnion hf,⟨?_,?_⟩,?_⟩
  · intro W hw
    obtain ⟨V,hw⟩ := mem_iUnion.mp hw
    have hs := (hg V).1 W hw
    exact ⟨hs.1.trans (hp.1 _ V.property).1,hs.2⟩
  · intro x hx
    obtain ⟨V,⟨hv,hxv⟩,hu⟩ := hp.2 x hx
    let v : F := ⟨V,hv⟩
    obtain ⟨W,⟨hw,hxw⟩,hwu⟩ := (hg v).2 x hxv
    refine ⟨W,⟨mem_iUnion.mpr ⟨v,hw⟩,hxw⟩,?_⟩
    rintro B ⟨hb,hxb⟩
    obtain ⟨b,hb⟩ := mem_iUnion.mp hb
    have he : b = v := Subtype.ext (hu _ ⟨b.property,((hg b).1 B hb).1 hxb⟩)
    exact hwu B ⟨he ▸ hb,hxb⟩
  · intro W hw
    obtain ⟨V,hw⟩ := mem_iUnion.mp hw
    exact hq V W hw

/-- Lemma 3.24 (lem:band-cells). Simultaneous definable incidence
partition for a finite family of sets. -/
theorem incidence_parts {d : ℕ} {S : OMinimal} {ι : Type} [Finite ι]
    {U : Set (Point d)} (hu : S.DefSet U) (T : ι → Set (Point d)) (ht : ∀ i, S.DefSet (T i)) :
    ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition U F ∧
      ∀ V ∈ F, S.DefSet V ∧ ∀ i, V ⊆ T i ∨ Disjoint V (T i) := by
  classical
  let c := fun x i ↦ decide (x ∈ T i)
  obtain ⟨F,hF,hp,hc⟩ := finite_parts U c
  refine ⟨F,hF,hp,?_⟩
  intro V hV
  obtain ⟨v,rfl⟩ := hc V hV
  constructor
  · have h (i : ι) : Test S (fun x ↦ c x i = v i) := by
      cases he : v i
      · exact iff_test (show Test S (fun x ↦ x ∈ T i) from ht i).neg (fun _ ↦ by simp [c])
      · exact iff_test (ht i) (fun _ ↦ by simp [c])
    exact iff_test ((show Test S (fun x ↦ x ∈ U) from hu).conj (Test.all _ h))
      (fun _ ↦ and_congr_right fun _ ↦ ⟨funext,fun e i ↦ congrFun e i⟩)
  · intro i
    cases he : v i
    · right
      exact disjoint_left.mpr fun x hx hxi ↦ by
        have e := (congrFun hx.2 i).trans he
        simp [c,hxi] at e
    · left
      intro x hx
      simpa [c] using (congrFun hx.2 i).trans he

#print axioms finite_parts
#print axioms refine_parts
#print axioms incidence_parts

end DefinableGradient.Levels.BandCells
