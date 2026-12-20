module

public import DefinableGradient.ScalarSide

/-! # Right intervals in the vertical fibers of a definable domain -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open OMinimal Formula Minimum

/-- Lemma 2.53 (nri:s2:diff). Each vertical fiber is
definable. Its decomposition on the line contains a full interval adjacent
to zero whenever zero belongs to its closure. -/
theorem vertical_interval {S : OMinimal} {m : ℕ} {D : Set (Point (m + 1))}
    (hD : S.DefSet D) (z : Point m) {T : Set ℝ}
    (hT : T = {s ∈ Ioi (0 : ℝ) | concatenate z (singletonCoord s) ∈ D})
    (h₀ : (0 : ℝ) ∈ closure T) :
    S.DefSet {x : Point 1 | x 0 ∈ T} ∧ ∃ η > (0 : ℝ), Ioo 0 η ⊆ T := by
  have hu : Tuple (fun _ : Point 1 ↦ z) := fun i ↦ Formula.const (z i)
  have hd : Test S (fun x : Point 1 ↦ x 0 ∈ T) := by
    rw [hT]
    exact ((Formula.const 0).lt (coord 0) S).conj
      ((hu.cat (coord 0).single).mem one_pos (Nat.succ_pos _) hD)
  have hf : ∃ᶠ s in 𝓝[>] (0 : ℝ), s ∈ T := frequently_nhdsWithin_iff.mpr
    ((mem_closure_iff_frequently.mp h₀).mono fun _ hs ↦ ⟨hs,(hT ▸ hs).1⟩)
  have hline : FiniteConvexUnion T := S.line ((S.defSet_pos one_pos _).mp hd)
  exact ⟨hd,mem_nhdsGT_iff_exists_Ioo_subset.mp (right_interval hline hf)⟩

#print axioms vertical_interval
end DefinableGradient.Unary
