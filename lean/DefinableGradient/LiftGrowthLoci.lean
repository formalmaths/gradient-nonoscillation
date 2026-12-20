module

public import DefinableGradient.LiftGrowthDef

/-! # Removing all large-entry sets from the retained base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}
    {E : Point C.m → Mat (C.m + 1)} {l : Fin C.m} {i' j : Fin (C.m + 1)}
    {i₀ : Fin (C.m + 1)} {s : Bool} {t : ℝ}

/-- Lemma 4.11 (nri:pk:lift, before eq:lift-growth). Test the
equality with the finite maximum by comparison to every signed entry. -/
theorem large_def (hd : ∀ ν, C.S.DefScalar U (score C E ν)) (ν : Index C) :
    C.S.DefSet (large C U E ν) := by
  have hm := C.positiveDim
  have ht : Test C.S (fun b ↦ ∃ t : ℝ, (b ∈ U ∧ t = score C E ν b) ∧
      scale C < t ∧ ∀ ι, ∃ v : ℝ, (b ∈ U ∧ v = score C E ι b) ∧ v ≤ t) := by
    apply exists_real hm
    have hp := Nat.succ_pos C.m
    refine Test.conj (scalar (hd ν) hp hm (first _ _) (second _ _ 0))
      (((Formula.const _).lt (second _ _ 0) C.S).conj (Test.all _ fun ι ↦ ?_))
    apply exists_real hp
    exact (scalar (hd ι) (Nat.succ_pos _) hm ((first C.m 1).lift 1) (second _ _ 0)).conj
      ((second _ _ 0).le ((second C.m 1 0).lift 1) C.S)
  apply iff_test ht
  intro b
  have h (ι) : score C E ι b ≤ alpha C E b :=
    Finset.le_sup' (fun j ↦ score C E j b) (Finset.mem_univ ι)
  constructor
  · rintro ⟨_,⟨hb,rfl⟩,hs,hall⟩
    refine ⟨hb,le_antisymm (h ν) ?_,hs.trans_le (h ν)⟩
    apply Finset.sup'_le
    intro ι _
    obtain ⟨_,⟨_,rfl⟩,he⟩ := hall ι
    exact he
  rintro ⟨hb,he,hs⟩
  exact ⟨_,⟨hb,rfl⟩,hs.trans_eq he.symm,fun ι ↦ ⟨_,⟨hb,rfl⟩,(h ι).trans_eq he.symm⟩⟩

/-- Lemma 4.11 (nri:pk:lift, after eq:lift-growth). By persistence
no large-entry set can belong to the family. Remove their finite union
from S and take the interior as in the manuscript. -/
theorem remove_large (hU : U ∈ C.family) (hS : S ∈ C.family) (hs : S ⊆ U)
    (hd : ∀ ν, C.S.DefSet (large C U E ν))
    (hn : ∀ b ∈ S, ∀ ν, ¬ Metric.closedBall b (C.a b) ⊆ large C U E ν) :
    let G := interior (S \ ⋃ ν, large C U E ν)
    G ∈ C.family ∧ G ⊆ U ∧ ∀ b ∈ G, alpha C E b ≤ scale C := by
  intro G
  have ht := (clearance_original C.toWidth).1
  have hc (ν) : C.U \ large C U E ν ∈ C.family := by
    apply (ht.choice _ (fun _ h ↦ hU.1 (show _ ∈ large C U E ν from h).1) (hd ν)).resolve_left
    intro hl
    obtain ⟨D,hD,h⟩ := (clearance_original C.toWidth).2.1 1 one_pos _ hl
    obtain ⟨b,hb,hb'⟩ := ht.member_nonempty (ht.inter_mem hS hD)
    exact hn b hb ν (by simpa only [one_mul] using h b hb')
  have hf (F : Finset (Index C)) : S \ (⋃ ν ∈ F, large C U E ν) ∈ C.family := by
    induction F using Finset.induction_on with
    | empty => simpa using hS
    | @insert ν F _ ih =>
      have he : S \ (⋃ ι ∈ insert ν F, large C U E ι) =
          (S \ (⋃ ι ∈ F, large C U E ι)) ∩ (C.U \ large C U E ν) := by
        ext b
        simp only [Finset.set_biUnion_insert,Set.mem_sdiff,mem_union,mem_inter_iff]
        have hu : b ∈ S → b ∈ C.U := fun h ↦ hS.1 h
        tauto
      rw [he]
      exact ht.inter_mem ih (hc ν)
  have hg : S \ ⋃ ν, large C U E ν ∈ C.family := by simpa using hf Finset.univ
  refine ⟨ht.interior_mem hg,interior_subset.trans (sdiff_subset.trans hs),?_⟩
  intro b hb
  have hb' := interior_subset hb
  obtain ⟨ν,_,he⟩ := Finset.exists_mem_eq_sup' (indices C) (fun ν ↦ score C E ν b)
  exact le_of_not_gt fun h ↦ hb'.2 (mem_iUnion.mpr ⟨ν,hs hb'.1,he.symm,h⟩)

#print axioms large_def
#print axioms remove_large

end DefinableGradient.Lift.Sample
