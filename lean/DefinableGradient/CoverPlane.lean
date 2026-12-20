module

public import DefinableGradient.CoverPlaneSheets
public import DefinableGradient.CoverExceptional
public import DefinableGradient.CoverRank
import Mathlib.Tactic.FinCases

/-! # All definable plane sets with empty interior have comparable pieces -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open Formula Minimum OMinimal
variable {S : OMinimal}

/-- Lemma 2.37 (pre:cover), alternative construction for every planar
definable set with empty interior. It includes the exceptional lines. -/
theorem plane_pieces {E : Set (Point 2)} (hd : S.DefSet E) (hi : interior E = ∅) :
    PlanePieces S E := by
  obtain ⟨B,hb,hdef,hn⟩ := planar_exceptional hd hi
  let L := {z : Point 2 | z 0 ∈ B}
  have hl : S.DefSet L := by
    apply iff_test ((coord (0 : Fin 2)).single.mem (by decide) one_pos hdef)
    intro z
    constructor
    · rintro ⟨t,ht,he⟩
      have h : t = z 0 := congrArg (fun v : Point 1 ↦ v 0) he
      exact h ▸ ht
    · exact fun hz ↦ ⟨_,hz,rfl⟩
  have hf : ∀ x, (slice (E \ L) x).Finite := by
    intro x
    by_cases hx : x ∈ B
    · exact (finite_empty.subset (fun t ht ↦ (ht.2 (show x ∈ B from hx)).elim))
    · exact (hn x hx).subset (fun _ h ↦ h.1)
  refine (finite_slices (S.difference hd hl) hf).join (exceptional_lines S hb) ?_
  intro z hz
  by_cases h : z ∈ L
  · exact Or.inr h
  · exact Or.inl ⟨hz,h⟩

/-- Lemma 2.37 (pre:cover). In dimension at most one each two-coordinate
projection has empty interior. Apply the planar construction to every pair. -/
theorem pair_pieces {n : ℕ} {E : Set (Point n)} (hd : S.DefSet E)
    (he : dimension E ≤ 1) (a b : Fin n) (hab : a ≠ b) :
    PlanePieces S ((fun x : Point n ↦ concatenate (singletonCoord (x a))
      (singletonCoord (x b))) '' E) := by
  let i : Fin 2 ↪ Fin n := ⟨![a,b], by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hab]⟩
  have hs : (fun x : Point n ↦ concatenate (singletonCoord (x a)) (singletonCoord (x b))) =
      (fun x : Point n ↦ (toLp 2 fun t : Fin 2 ↦ x (i t) : Point 2)) := by
    funext x
    ext t
    fin_cases t <;> rfl
  rw [hs]
  apply plane_pieces (Boundary.coord_def S hd i)
  by_contra h
  have h₂ : ((2 : ℕ) : EReal) ≤ dimension E :=
    le_sSup ⟨2,i,rfl,ne_empty_iff_nonempty.mp h⟩
  exact (show ¬ ((2 : ℕ) : EReal) ≤ 1 by norm_num) (h₂.trans he)

#print axioms plane_pieces
#print axioms pair_pieces

end DefinableGradient.Cover
