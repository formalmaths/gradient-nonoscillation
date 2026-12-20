module

public import DefinableGradient.CoverLinePartition
public import DefinableGradient.CoverLineDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The geometric decomposition for a definable height on the line -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover), the secant identity on one convex interval,
including coincident endpoints. -/
theorem line_secant {I : Set ℝ} {f d : ℝ → ℝ} (hi : Convex ℝ I)
    (hd : ∀ x ∈ I, HasDerivAt f (d x) x) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ c ∈ I, |f x - f y| = |d c| * |x - y| := by
  have h (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
      ∃ c ∈ I, |f b - f a| = |d c| * |b - a| := by
    have hs := hi.ordConnected.out ha hb
    have hsub := Ioo_subset_Icc_self.trans hs
    have hc : ContinuousOn f (Icc a b) :=
      fun t ht ↦ (hd t (hs ht)).continuousAt.continuousWithinAt
    obtain ⟨c, hci, he⟩ := exists_hasDerivAt_eq_slope f d hab hc (fun t ht ↦ hd t (hsub ht))
    refine ⟨c, hsub hci, ?_⟩
    rw [← abs_mul, he, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · rw [abs_sub_comm (f x), abs_sub_comm x]
    exact h x y hx hy hxy
  · exact ⟨x, hx, by simp⟩
  · exact h y x hy hx hxy

/-- Lemma 2.37 (pre:cover), alternative proof of the projection step
for a definable graph over an arbitrary subset of the line. On each
piece the horizontal or vertical projection has a 1-Lipschitz height. -/
theorem line_partition {S : OMinimal} {A : Set ℝ} {f : ℝ → ℝ}
    (hf : S.DefScalar (singletonCoord '' A) (fun x ↦ f (x 0))) :
    ∃ P : Set (Set ℝ), P.Finite ∧ ⋃₀ P = A ∧ P.PairwiseDisjoint id ∧
      ∀ I ∈ P, I.Nonempty ∧ Convex ℝ I ∧ S.DefSet (singletonCoord '' I) ∧
        S.DefScalar (singletonCoord '' I) (fun x ↦ f (x 0)) ∧
        ((∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ |x - y|) ∨
         (∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ |f x - f y|)) := by
  obtain ⟨U, hs, hfin, d, hd, h₁, h₂⟩ := line_derivative hf
  have hr (I : Set ℝ) (hc : Convex ℝ I) (hI : I ⊆ A) :
      S.DefScalar (singletonCoord '' I) (fun x ↦ f (x 0)) :=
    S.defMap_subset one_pos one_pos hf (Arc.real_range S hc) (image_mono hI)
  refine join_intervals hs ?_ (point_intervals hfin ?_)
  · refine join_intervals (show {x ∈ U | |d x| ≤ 1} ⊆ U from sep_subset _ _) ?_ ?_
    · obtain ⟨P, hp, hu, hj, het⟩ := finite_intervals h₁
      refine ⟨P, hp, hu, hj, ?_⟩
      intro I hI
      obtain ⟨hne, hc, hsub⟩ := het I hI
      refine ⟨hne, hc, Arc.real_range S hc, hr I hc (fun _ h ↦ hs (hsub h).1), Or.inl ?_⟩
      intro x hx y hy
      obtain ⟨c, hci, he⟩ := line_secant hc (d := d) (fun t ht ↦ hd t (hsub ht).1) hx hy
      rw [he]
      exact mul_le_of_le_one_left (abs_nonneg _) (hsub hci).2
    · obtain ⟨P, hp, hu, hj, het⟩ := finite_intervals h₂
      refine ⟨P, hp, hu, hj, ?_⟩
      intro I hI
      obtain ⟨hne, hc, hsub⟩ := het I hI
      refine ⟨hne, hc, Arc.real_range S hc, hr I hc (fun _ h ↦ hs (hsub h).1), Or.inr ?_⟩
      intro x hx y hy
      obtain ⟨c, hci, he⟩ := line_secant hc (d := d) (fun t ht ↦ hd t (hsub ht).1) hx hy
      rw [he]
      exact le_mul_of_one_le_left (abs_nonneg _)
        (le_of_not_gt fun h ↦ (hsub hci).2 ⟨(hsub hci).1, h.le⟩)
  · intro x hx
    have hi := convex_singleton (𝕜 := ℝ) x
    refine ⟨singleton_nonempty _, hi, Arc.real_range S hi,
      hr _ hi (singleton_subset_iff.mpr hx.1), Or.inl ?_⟩
    simp

/-- Lemma 2.37 (pre:cover), the whole-line specialization, with no
assumption of boundedness or global continuity. -/
theorem line_partition_univ {S : OMinimal} {f : ℝ → ℝ}
    (hf : S.DefScalar univ (fun x : Point 1 ↦ f (x 0))) :
    ∃ P : Set (Set ℝ), P.Finite ∧ ⋃₀ P = univ ∧ P.PairwiseDisjoint id ∧
      ∀ I ∈ P, I.Nonempty ∧ Convex ℝ I ∧ S.DefSet (singletonCoord '' I) ∧
        S.DefScalar (singletonCoord '' I) (fun x ↦ f (x 0)) ∧
        ((∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ |x - y|) ∨
         (∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ |f x - f y|)) := by
  have he : singletonCoord '' univ = univ := by
    apply eq_univ_of_forall
    intro x
    refine ⟨x 0, mem_univ _, ?_⟩
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  exact line_partition (S := S) (A := univ) (f := f) (by rwa [he])

#print axioms line_secant
#print axioms line_partition
#print axioms line_partition_univ
end DefinableGradient.Cover
