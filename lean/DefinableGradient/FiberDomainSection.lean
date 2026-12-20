module

public import DefinableGradient.CoverOpenBandsPair
public import DefinableGradient.CoverEnumerate
public import DefinableGradient.FrameSmooth
public import DefinableGradient.FiberGerm

/-! # First positive section of the vertical boundary -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open Formula OMinimal Minimum Cover

variable {S : OMinimal} {m : ℕ} {O : Set (Point (m + 1))}

/-- Lemma 2.53 (nri:s2:diff), the cap section at one and the positive
fiber-frontier heights form a nonempty finite definable family. Choose
the least of these as the ceiling of the first positive strip. -/
theorem first_positive_section (hd : S.DefSet O) :
    ∃ g : Point m → ℝ, S.DefScalar univ g ∧ ∀ x, 0 < g x ∧
      ∀ t ∈ frontier {r : ℝ | concatenate x (singletonCoord r) ∈ O}, 0 < t → g x ≤ t := by
  let F := fun x ↦ {r : ℝ | concatenate x (singletonCoord r) ∈ O}
  let B := fun x ↦ insert 1 (frontier (F x) ∩ Ioi (0 : ℝ))
  have hF : ScalarFamily S F :=
    ((first m 1).cat (coord (Fin.last m)).single).mem (Nat.succ_pos _) (Nat.succ_pos _) hd
  have hB : ScalarFamily S B :=
    ((coord (Fin.last m)).eq (Formula.const 1) S).disj
      ((show Test S (fun z : Point (m + 1) ↦ z (Fin.last m) ∈ frontier (F (fstCoord m 1 z)))
        from hF.fiber_frontier).conj ((Formula.const 0).lt (coord (Fin.last m)) S))
  have hf (x) : (B x).Finite := ((hF.fiber_frontier_finite x).inter_of_left _).insert _
  have hn (x) : (B x).Nonempty := ⟨1,mem_insert _ _⟩
  have hl : ∃ g : Point m → ℝ, S.DefScalar univ g ∧ ∀ x, IsLeast (B x) (g x) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨g,hg⟩ := (hf 0).isCompact.exists_isLeast (hn 0)
      refine ⟨fun _ ↦ g,?_,fun x ↦ (Subsingleton.elim x 0).symm ▸ hg⟩
      apply scalar_of_test
      exact (Test.true_test S _).conj ((second 0 1 0).eq (Formula.const g) S)
    · obtain ⟨g,hg,h⟩ := hB.first_value hm hf
      exact ⟨g,hg,fun x ↦ (h x).1 (hn x)⟩
  obtain ⟨g,hg,hl⟩ := hl
  refine ⟨g,hg,fun x ↦ ⟨?_,fun t ht hpos ↦ (hl x).2 (mem_insert_of_mem _ ⟨ht,hpos⟩)⟩⟩
  rcases (hl x).1 with he | hfr
  · rw [he]
    exact zero_lt_one
  · exact hfr.2

/-- Lemma 2.53 (nri:s2:diff), maximality of the first strip. If the
open fiber contains a right neighborhood of zero, every height below
its first positive boundary (or the cap) belongs to that fiber. -/
theorem first_strip_inside {F : Set ℝ} (ho : IsOpen F) {g : ℝ} (hg : 0 < g)
    (hb : ∀ t ∈ frontier F, 0 < t → g ≤ t) {η : ℝ} (hη : 0 < η)
    (hs : Ioo 0 η ⊆ F) : Ioo 0 g ⊆ F := by
  intro s hs'
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (lt_min hη hg)
  refine interval_inside ho (hs ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩) ?_
  intro y hy hf
  have htg := ht.2.trans_le (min_le_right _ _)
  have hI : uIcc t s ⊆ Ioo 0 g :=
    (convex_Ioo (𝕜 := ℝ) 0 g).ordConnected.uIcc_subset ⟨ht.1,htg⟩ hs'
  exact (hI hy).2.not_ge (hb y hf (hI hy).1)

#print axioms first_positive_section
#print axioms first_strip_inside
end DefinableGradient.Unary
