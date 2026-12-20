module

public import DefinableGradient.BandCellsCylinder

/-! # Simultaneous cylindrical decomposition in all coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks

/-- Lemma 3.24 (lem:band-cells). The simultaneous cylindrical C²
decomposition for finitely many sets. At each stage decompose the
preceding coordinates compatibly with all possible stack bases. -/
theorem cylindrical_partition (S : OMinimal) (d : ℕ) :
    ∀ {ι : Type} [Finite ι] (A : ι → Set (Point d)), (∀ i, S.DefSet (A i)) →
      ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition univ F ∧
        ∀ W ∈ F, S.DefSet W ∧ Cylinder S W ∧ ∀ i, W ⊆ A i ∨ Disjoint W (A i) := by
  induction d with
  | zero =>
    intro ι _ A _
    refine ⟨{univ},finite_singleton _,⟨?_,?_⟩,?_⟩
    · rintro _ (rfl : _ = univ)
      exact ⟨Subset.rfl,univ_nonempty⟩
    · intro x _
      exact ⟨univ,⟨rfl,mem_univ _⟩,fun _ h ↦ h.1⟩
    · rintro _ (rfl : _ = univ)
      refine ⟨S.all_zero _,.point,fun i ↦ ?_⟩
      rcases (A i).eq_empty_or_nonempty with h|h
      · right
        simp [h]
      · left
        rw [h.eq_univ]
  | succ d ih =>
    intro ι _ A ha
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · obtain ⟨q,h,hh,hs,ho,hc⟩ := point_stack ha
      simpa only [preimage_univ] using
        cylinder_step (S.all_zero _) univ_nonempty .point hh hs (fun x _ ↦ ho x) hc
    obtain ⟨F,hF,hp,h⟩ := regular_stacks hd (Test.true_test S _) ha
    have : Finite F := hF.to_subtype
    obtain ⟨G,hG,hg,hc⟩ := ih (fun V : F ↦ V.val) (fun V ↦ (h V V.property).1)
    apply refine_parts (hG.image _) (over_bases hg)
    rintro _ ⟨W,hw,rfl⟩
    obtain ⟨hwdef,hwc,hwA⟩ := hc W hw
    have hne := (hg.1 W hw).2
    obtain ⟨x,hx⟩ := hne
    obtain ⟨V,⟨hv,hxv⟩,_⟩ := hp.2 x (mem_univ _)
    have hsub : W ⊆ V := (hwA ⟨V,hv⟩).resolve_right (fun h ↦ disjoint_left.mp h hx hxv)
    obtain ⟨_,q,g,hh,hs,ho,hc⟩ := h V hv
    exact cylinder_step hwdef ⟨x,hx⟩ hwc hh (fun i ↦ (hs i).mono hsub)
      (fun x hx ↦ ho x (hsub hx)) (fun i ↦ (hc i).restrict hsub)

#print axioms cylindrical_partition

end DefinableGradient.Levels.BandCells
