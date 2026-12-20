module

public import DefinableGradient.WorkPrimitiveContinuous
public import DefinableGradient.GraphCoverOriginal
public import DefinableGradient.BlockRotateRank
public import DefinableGradient.CoverUniform
public import DefinableGradient.CoverSheets

/-! # Uniform finiteness in the scalar fibers -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

open Cover

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-variation, eq:kernel-mass),
the external uniform finiteness theorem needs the scalar family pulled
back along each lower-dimensional graph. -/
theorem graph_family {m : ℕ} (hm : 0 < m) {S : OMinimal} {B : Point (m + 1) → Set ℝ}
    (hd : ScalarFamily S B) (R : Point (m + 1) ≃ₗᵢ[ℝ] Point (m + 1))
    {g : Point m → Point 1} (hg : S.DefMap univ g) :
    ScalarFamily S (fun u ↦ B (R.symm (concatenate u (g u)))) := by
  let u := fstCoord m 1
  have h : Test S (fun x : Point (m + 1) ↦ ∃ v : Point 1, (u x ∈ univ ∧ v = g (u x)) ∧
      x (Fin.last m) ∈ B (R.symm (concatenate (u x) v))) := by
    apply exists_point (Nat.succ_pos _) one_pos
    exact (graph hg (Nat.succ_pos _) hm ((first m 1).lift 1) (second _ _)).conj
      (hd.test (Nat.succ_pos _) ((((first m 1).lift 1).cat (second _ _)).rotate R.symm)
        ((coord (Fin.last m)).lift 1))
  apply iff_test h
  intro x
  exact ⟨by rintro ⟨_,⟨_,rfl⟩,he⟩; exact he,fun hx ↦ ⟨_,⟨mem_univ _,rfl⟩,hx⟩⟩

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-variation, eq:kernel-mass).
Proof of the external uniform finiteness input for finite scalar fibers.
Use the generic bound, then apply the accepted Lemma 2.37 to its exceptional
base and induct in one lower parameter dimension. -/
theorem finite_uniform (S : OMinimal) (m : ℕ) :
    ∀ B : Point m → Set ℝ, ScalarFamily S B → (∀ u, (B u).Finite) →
      ∃ N : ℕ, ∀ u, (B u).ncard ≤ N := by
  induction m with
  | zero =>
    intro B _ _
    exact ⟨(B 0).ncard,fun u ↦ by rw [Subsingleton.elim u 0]⟩
  | succ m ih =>
    intro B hd hf
    obtain ⟨V,N,hv,hN⟩ := generic_uniform (Nat.succ_pos m) hd hf
    let E := (univ : Set (Point (m + 1))) \ V
    have he : S.DefSet E := S.difference (Test.true_test S _) hv.defSet
    have hdim := dim_of_empty (Boundary.small_interior E hv.exceptional)
    have hcov : ∃ (p : ℕ+) (R : Fin p → Point (m + 1) ≃ₗᵢ[ℝ] Point (m + 1))
        (g : Fin p → Point m → Point 1),
        (∀ i, S.DefMap univ (g i) ∧ ∃ K, LipschitzWith K (g i)) ∧
        ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (g i u) := by
      have hh := graph_cover_original S ⟨m + 1,Nat.succ_pos m⟩ m E he hdim (Nat.lt_succ_self _)
      let P := fun k : ℕ ↦ ∃ (p : ℕ+) (R : Fin p → Point (m + 1) ≃ₗᵢ[ℝ] Point (m + 1))
          (g : Fin p → Point m → Point k),
          (∀ i, S.DefMap univ (g i) ∧ ∃ K, LipschitzWith K (g i)) ∧
          ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (g i u)
      exact (congrArg P (show m + 1 - m = 1 by omega)).mp hh
    obtain ⟨p,R,g,hg,hc⟩ := hcov
    let A := fun i u ↦ B ((R i).symm (concatenate u (g i u)))
    have h (i : Fin p) : ∃ M : ℕ, ∀ u, (A i u).ncard ≤ M := by
      rcases Nat.eq_zero_or_pos m with h0 | hm
      · subst m
        exact ⟨(A i 0).ncard,fun u ↦ by rw [Subsingleton.elim u 0]⟩
      · exact ih (A i) (graph_family hm hd (R i) (hg i).1) (fun _ ↦ hf _)
    choose M hM using h
    refine ⟨max N (Finset.univ.sup M),fun x ↦ ?_⟩
    by_cases hx : x ∈ V
    · exact (hN x hx).trans (le_max_left _ _)
    obtain ⟨i,u,_,hu⟩ := hc x ⟨mem_univ _,hx⟩
    have hr : R i x = concatenate u (g i u) := PiLp.ext fun j ↦ hu j j rfl
    have heq : A i u = B x := by simp only [A,← hr,LinearIsometryEquiv.symm_apply_apply]
    rw [← heq]
    exact (hM i u).trans ((Finset.le_sup (f := M) (Finset.mem_univ i)).trans
      (le_max_right _ _))

#print axioms graph_family
#print axioms finite_uniform

end DefinableGradient.Levels.WorkPrimitive
