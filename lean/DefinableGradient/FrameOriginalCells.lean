module

public import DefinableGradient.FrameOriginalCover

/-! # Cylindrical Cᵖ cells in the original coordinate order -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart.FrameCells
open Time Formula Minimum OMinimal

open Levels.BandCells Cover Blocks ScalarCounts
variable {S : OMinimal} {d q : ℕ} {U : Set (Point d)} {ι : Type} [Finite ι]
    {A : ι → Set (Point (d + 1))} {h : Fin q → Point d → ℝ}
variable (p : ℕ)

/-- Lemma 2.46 (nri:s2:frame). The order of the defining heights
of a cylindrical cell is the prescribed finite order p. -/
inductive CellAt (S : OMinimal) (p : ℕ) : {d : ℕ} → Set (Point d) → Prop where
  | point : CellAt S p (univ : Set (Point 0))
  | sectionCell {d q : ℕ} {U : Set (Point d)} {h : Fin q → Point d → ℝ}
      (base : CellAt S p U) (hd : ∀ i, S.DefScalar univ (h i))
      (hs : ∀ i, ContDiffOn ℝ p (h i) U)
      (ho : ∀ x ∈ U, StrictMono (fun i ↦ h i x)) (j : Fin q) :
      CellAt S p (stackSection U h j)
  | stripCell {d q : ℕ} {U : Set (Point d)} {h : Fin q → Point d → ℝ}
      (base : CellAt S p U) (hd : ∀ i, S.DefScalar univ (h i))
      (hs : ∀ i, ContDiffOn ℝ p (h i) U)
      (ho : ∀ x ∈ U, StrictMono (fun i ↦ h i x)) (k : Fin (q + 1)) :
      CellAt S p (stackBand U h k)

/-- Lemma 2.46 (nri:s2:frame). Refine the stack bases to obtain Cᵖ
height functions simultaneously while preserving every incidence. -/
theorem stacks_at (hd : 0 < d) (hu : S.DefSet U) (ha : ∀ i, S.DefSet (A i)) :
    ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition U F ∧
      ∀ V ∈ F, S.DefSet V ∧ ∃ (q : ℕ) (h : Fin q → Point d → ℝ),
        (∀ i, S.DefScalar univ (h i)) ∧ (∀ i, ContDiffOn ℝ p (h i) V) ∧
        (∀ x ∈ V, StrictMono (fun i ↦ h i x)) ∧ ∀ i, StackCompatible V h (A i) := by
  obtain ⟨F,hF,hp,hc⟩ := stack_partition hd hu ha
  apply refine_parts hF hp
  intro V hv
  obtain ⟨hV,q,h,hh,ho,ha⟩ := hc V hv
  obtain ⟨G,hG,hg,hs⟩ := regular_partition p one_pos hV
    (f := fun i ↦ singletonCoord ∘ h i) (fun i ↦ scalar_on_base (hh i) hV)
  refine ⟨G,hG,hg,?_⟩
  intro W hw
  have hsub := (hg.1 W hw).1
  exact ⟨(hs W hw).1,q,h,hh,fun i ↦ contDiffOn_euclidean.mp ((hs W hw).2 i) 0,
    fun x hx ↦ ho x (hsub hx),fun i ↦ (ha i).restrict hsub⟩

omit [Finite ι] in
/-- Lemma 2.46 (nri:s2:frame). Each compatible stack yields the
sections and strips over its base cell. -/
theorem lift_stack (hu : S.DefSet U) (hne : U.Nonempty) (hc : CellAt S p U)
    (hh : ∀ i, S.DefScalar univ (h i)) (hs : ∀ i, ContDiffOn ℝ p (h i) U)
    (ho : ∀ x ∈ U, StrictMono (fun i ↦ h i x)) (ha : ∀ i, StackCompatible U h (A i)) :
    ∃ F : Set (Set (Point (d + 1))), F.Finite ∧ IsPartition (fstCoord d 1 ⁻¹' U) F ∧
      ∀ W ∈ F, S.DefSet W ∧ CellAt S p W ∧ ∀ i, W ⊆ A i ∨ Disjoint W (A i) := by
  obtain ⟨F,hF,hp,ht⟩ := stack_cells ho
  refine ⟨F,hF,hp,?_⟩
  intro W hw
  rcases ht W hw with ⟨j,rfl⟩|⟨k,rfl⟩
  · exact ⟨scalar_on_base (hh j) hu,.sectionCell hc hh hs ho j,fun i ↦ (ha i).1 j⟩
  · exact ⟨strip_def hu hne hh k,.stripCell hc hh hs ho k,fun i ↦ (ha i).2 k⟩

/-- Lemma 2.46 (nri:s2:frame). Simultaneous cylindrical Cᵖ
decomposition for finitely many definable sets. Recursively decompose
the previous coordinates compatibly with the stack bases. -/
theorem partition (S : OMinimal) (d : ℕ) :
    ∀ {ι : Type} [Finite ι] (A : ι → Set (Point d)), (∀ i, S.DefSet (A i)) →
      ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition univ F ∧
        ∀ W ∈ F, S.DefSet W ∧ CellAt S p W ∧ ∀ i, W ⊆ A i ∨ Disjoint W (A i) := by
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
    · obtain ⟨q,h,hh,_,ho,hc⟩ := point_stack ha
      simpa only [preimage_univ] using
        lift_stack p (S.all_zero _) univ_nonempty .point hh
          (fun i ↦ (contDiffOn_const (c := h i 0)).congr fun x _ ↦
            congrArg (h i) (Subsingleton.elim x 0)) (fun x _ ↦ ho x) hc
    obtain ⟨F,hF,hp,h⟩ := stacks_at p hd (Test.true_test S _) ha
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
    exact lift_stack p hwdef ⟨x,hx⟩ hwc hh (fun i ↦ (hs i).mono hsub)
      (fun x hx ↦ ho x (hsub hx)) (fun i ↦ (hc i).restrict hsub)

#print axioms CellAt
#print axioms stacks_at
#print axioms lift_stack
#print axioms partition

end DefinableGradient.NormalChart.FrameCells
