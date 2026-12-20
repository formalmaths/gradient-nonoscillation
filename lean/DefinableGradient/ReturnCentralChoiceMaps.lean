module

public import DefinableGradient.ReturnCentralChoiceGraph
public import DefinableGradient.RowsCells
public import DefinableGradient.ClearanceVector
import Mathlib.Tactic.Linarith

/-! # Lemma 6.4 (nri:central), the two bounded definable witnesses and a common smooth base -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Central
open OMinimal Formula Minimum WithLp NormalChart Cover NormalChart.Rows

variable (C : Anchored) {E : Set (Point C.m)}
  {A G : Set (Point C.m × Point 2)}
  {F : Point C.m × Point 2 → Point (C.k.val + 1)} {ν τ : ℝ}

/-- Lemma 6.4 (nri:central), eq:central-exception and eq:central-choice.
Select φ on the projection X of the exceptional fibers, set ϑ to the value
of the observed map there and extend both maps by zero to the rest of E. -/
theorem choose_maps (he : E ∈ C.family) (ha : IsOpen A) (hb : Bornology.IsBounded (F '' A))
    (hc : ContDiffOn ℝ 1 F A) (hf : DefPairMap C.S A F) (hsub : G ⊆ A)
    (hg : C.S.DefSet ((fun z ↦ concatenate z.1 z.2) '' G)) (hs : ∀ z ∈ G, z.1 ∈ E ∧ ‖z.2‖ ≤ 3)
    (ν : ℝ) :
    let X := {y ∈ E | (candidates C G F ν y).Nonempty}
    C.S.DefSet X ∧ ∃ (φ : Point C.m → Point 2) (ϑ : Point C.m → Point (C.k.val + 1)),
      C.S.DefMap E φ ∧ Bornology.IsBounded (φ '' E) ∧ C.S.DefMap E ϑ ∧
      Bornology.IsBounded (ϑ '' E) ∧
      ∀ y ∈ X, φ y ∈ candidates C G F ν y ∧ ϑ y = F (y, φ y) := by
  intro X
  have hm : 0 < C.m := C.positiveDim
  have htwo : 0 < 2 := by decide
  have htest := candidates_def C he ha hc hf hsub hg (fun z hz ↦ (hs z hz).1) ν
  have hd : C.S.DefSet X := Test.conj (P := fun y ↦ y ∈ E) he.2.1
    (exists_point hm htwo (P := fun y v ↦ v ∈ candidates C G F ν y) htest)
  obtain ⟨f,hf',hsel⟩ := htest.choice hm htwo hd (fun _ hx ↦ hx.2)
  have hmem (y) (hy : y ∈ X) := (hsel y hy).1
  have hbf : Bornology.IsBounded (f '' X) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨3,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (hs _ (hmem y hy)).2
  let g := fun y ↦ F (y,f y)
  have hbg : Bornology.IsBounded (g '' X) := by
    apply hb.subset
    rintro _ ⟨y,hy,rfl⟩
    exact mem_image_of_mem F (hsub (hmem y hy))
  have hg' : C.S.DefMap X g := by
    let r := C.k.val + 1
    let d := C.m + r
    let u := fstCoord C.m r
    let t := last C.m r
    have ht : Test C.S (fun x : Point d ↦ ∃ v : Point 2, (u x ∈ X ∧ v = f (u x)) ∧
        (concatenate (u x) v ∈ packed A ∧ t x = Rows.joint F (concatenate (u x) v))) := by
      apply exists_point (Nat.add_pos_left hm _) htwo
      have hd' : 0 < d + 2 := Nat.succ_pos _
      exact (graph hf' hd' hm ((first C.m r).lift 2) (second d 2)).conj
        (graph (packed_def hf) hd' (Nat.succ_pos _) (((first C.m r).lift 2).cat
          (second d 2)) ((second C.m r).lift 2))
    apply map_of_test
    apply iff_test ht
    intro x
    simp only [packed,Rows.joint,mem_preimage,Function.comp_apply,unpack_cat]
    constructor
    · rintro ⟨v,⟨hx,rfl⟩,_,hx'⟩
      exact ⟨hx,hx'⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨_,⟨hx,rfl⟩,hsub (hmem _ hx),hx'⟩
  obtain ⟨φ,hφ,hφb,hφe⟩ := extend_zero C he hd hf' hbf
  obtain ⟨ϑ,hϑ,hϑb,hϑe⟩ := extend_zero C he hd hg' hbg
  refine ⟨hd,φ,ϑ,hφ,hφb,hϑ,hϑb,?_⟩
  intro y hy
  rw [hφe hy,hϑe hy]
  exact ⟨hsel y hy,rfl⟩

#print axioms choose_maps

/-- Lemma 6.4 (nri:central), smooth-cell restriction after eq:central-choice.
The complete family retains an open set avoiding X minus its interior. -/
theorem smooth_base (he : E ∈ C.family) {X : Set (Point C.m)} (hs : X ⊆ E)
    (hd : C.S.DefSet X) {φ : Point C.m → Point 2} {ϑ : Point C.m → Point (C.k.val + 1)}
    (hφ : C.S.DefMap E φ) (hϑ : C.S.DefMap E ϑ) :
    ∃ V ∈ C.family, IsOpen V ∧ V ⊆ E ∧ X ∩ V ⊆ interior X ∧
      ContDiffOn ℝ 1 φ V ∧ ContDiffOn ℝ 1 ϑ V := by
  have ht := C.toWidth.complete_family
  obtain ⟨V,hv,hve,_,ho,_,hc⟩ := smooth_cell ht he (by decide) hφ
  obtain ⟨W,hw,hwe,_,ho',_,hc'⟩ := smooth_cell ht he (Nat.succ_pos _) hϑ
  have hd' := C.S.difference hd (C.S.interior_def hd)
  have hbad := (ht.choice _ (sdiff_subset.trans (hs.trans he.1)) hd').resolve_left
    (fun h ↦ (dimension_diff_interior_lt (m := ⟨C.m,C.positiveDim⟩) X).ne (ht.full _ h))
  have hA := ht.interior_mem (ht.inter_mem (ht.inter_mem hv hw) hbad)
  refine ⟨_,hA,isOpen_interior,fun _ h ↦ hve (interior_subset h).1.1,?_,?_,?_⟩
  · exact fun _ h ↦ Classical.byContradiction fun hn ↦ (interior_subset h.2).2.2 ⟨h.1,hn⟩
  · exact (hc.of_le (by norm_num)).mono (fun _ h ↦ (interior_subset h).1.1)
  · exact (hc'.of_le (by norm_num)).mono (fun _ h ↦ (interior_subset h).1.2)

#print axioms smooth_base

end DefinableGradient.Return.Central
