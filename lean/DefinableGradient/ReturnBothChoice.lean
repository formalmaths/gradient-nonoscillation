module

public import DefinableGradient.ReturnBothSide
public import DefinableGradient.CoverSectionChoice
public import DefinableGradient.GenericOpen
public import DefinableGradient.RankJacobian
public import DefinableGradient.AmbientMetric

/-! # A continuous choice of a missing height on open cells -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Both
open OMinimal Formula Minimum NormalChart Time Excursions


variable {m : ℕ} {S : OMinimal} {W : Set (Point m)} {P : Set (Point m × ℝ)}

local notation "H₀" => Icc (1 / 2 : ℝ) 1

/-- Lemma 6.2 (nri:legs, after eq:return-side-hit). The exceptional
bases 𝔑 for a single side test. -/
def missing (W : Set (Point m)) (P : Set (Point m × ℝ)) :=
  {y ∈ W | ∃ v ∈ H₀, (y,v) ∉ P}

/-- Lemma 6.2 (nri:legs, after eq:return-side-hit). Project the missing
heights, choose one definably, and pass to the open continuity cells.
On the zero-dimensional base every such choice is already continuous. -/
theorem missing_choice (hw : S.DefSet W) (hd : DefProduct S P) :
    S.DefSet (missing W P) ∧
    ∃ V ⊆ missing W P, IsOpen V ∧ S.DefSet V ∧
      dimension (missing W P \ V) < (m : EReal) ∧
      ∃ α : Point m → ℝ, S.DefScalar V α ∧ ContinuousOn α V ∧
        ∀ y ∈ V, α y ∈ H₀ ∧ (y, α y) ∉ P := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hs : missing W P = ∅ ∨ missing W P = univ :=
      (missing W P).eq_empty_or_nonempty.imp_right fun h ↦ h.eq_univ
    have ho : IsOpen (missing W P) := by rcases hs with h|h <;> simp [h]
    have hn := (S.defSet_zero _).mpr hs
    have hx (y) (hy : y ∈ missing W P) : ∃ v ∈ H₀, (y,v) ∉ P := hy.2
    choose! α hα hP using hx
    have hc : ContinuousOn α (missing W P) := by
      apply (continuousOn_const (c := α 0)).congr
      exact fun y _ ↦ congrArg α (Subsingleton.elim y 0)
    exact ⟨hn,_,Subset.rfl,ho,hn,Boundary.small_of_interior _ (by simp),
      α,RankAux.point_def _ _ _,hc,fun y hy ↦ ⟨hα y hy,hP y hy⟩⟩
  let Q := fun y ↦ {w : Point 1 | y ∈ W ∧ w 0 ∈ H₀ ∧ (y,w 0) ∉ P}
  have hQ : Cover.Fibers S Q := by
    have ht := (second m 1 0).inSet S (convex_Icc (1/2) 1)
    have hP := (((first m 1).cat (second m 1 0).single).mem (Nat.succ_pos _)
      (Nat.succ_pos _) hd).neg
    apply iff_test (((first m 1).mem (Nat.succ_pos _) hm hw).conj (ht.conj hP))
    intro z
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      not_congr (pair_mem (fstCoord m 1 z, Formula.last m 1 z 0))
  have hn : S.DefSet (missing W P) := by
    apply iff_test (exists_point hm one_pos (P := fun y w ↦ w ∈ Q y) hQ)
    exact fun y ↦ ⟨fun ⟨w,hy,hv,hp⟩ ↦ ⟨hy,w 0,hv,hp⟩,
      fun ⟨hy,v,hv,hp⟩ ↦ ⟨singletonCoord v,hy,hv,hp⟩⟩
  obtain ⟨f,hf,hsel⟩ := hQ.choice hm one_pos hn
    (fun _ ⟨hy,v,hv,hp⟩ ↦ ⟨singletonCoord v,hy,hv,hp⟩)
  let α := fun y ↦ f y 0
  have hdα : S.DefScalar (missing W P) α := RankAux.coord_def hm one_pos hf 0
  obtain ⟨V,hV,hc⟩ := Generic.generic_continuous hm isOpen_interior
    (S.defMap_subset hm one_pos hdα (S.interior_def hn) interior_subset)
  have hs := hV.sub.trans interior_subset
  refine ⟨hn,V,hs,hV.op,hV.defSet,?_,α,S.defMap_subset hm one_pos hdα hV.defSet hs,
    hc,fun y hy ↦ (hsel y (hs hy)).2⟩
  apply Boundary.small_of_interior
  by_contra he
  obtain ⟨y,hy⟩ := ne_empty_iff_nonempty.mp he
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (hV.dense (interior_mono sdiff_subset hy))
    _ isOpen_interior hy
  exact (interior_subset hz).2 hz'

#print axioms missing
#print axioms missing_choice

end DefinableGradient.Return.Both
