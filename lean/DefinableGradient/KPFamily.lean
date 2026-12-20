module

public import DefinableGradient.KPCells
public import DefinableGradient.CoverDense

/-! # The individual cells needed from Proposition 1.4 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum Cover

variable {m r : ℕ} {C B : ℝ≥0} {E : Set (Point m)}

/-- Lemma 2.37 (pre:cover). Definable nonempty L-regular cell in some orthogonal coordinates. -/
def Piece (S : OMinimal) (A : Set (Point m)) : Prop :=
  S.DefSet A ∧ A.Nonempty ∧ ∃ (R : Point m ≃ₗᵢ[ℝ] Point m) (C : ℝ≥0) (r : ℕ),
    Standard C (R '' A) r

/-- Lemma 2.37 (pre:cover). Only the derivative bound changes. -/
theorem Height.enlarge {f : Point m → ℝ} (hf : Height C E f) (h : C ≤ B) : Height B E f := by
  refine ⟨hf.1, ?_⟩
  intro x hx
  obtain ⟨L,hd,hb⟩ := hf.2 x hx
  exact ⟨L,hd,hb.trans (show (C : ℝ) ≤ B from h)⟩

/-- Lemma 2.37 (pre:cover). A common larger constant works for all boundary functions. -/
theorem Band.enlarge {I : Point m → Set ℝ} (hi : Band C E I) (h : C ≤ B) :
    Band B E I := by
  cases hi with
  | full => exact .full
  | above hf => exact .above (hf.enlarge h)
  | below hf => exact .below (hf.enlarge h)
  | between hf hg ht => exact .between (hf.enlarge h) (hg.enlarge h) ht

/-- Lemma 2.37 (pre:cover). Use the maximum of the finitely many bounds when needed. -/
theorem Standard.enlarge (hs : Standard C E r) (h : C ≤ B) : Standard B E r := by
  induction hs with
  | point => exact .point
  | graph _ hf ih => exact .graph ih (hf.enlarge h)
  | band _ hi ih => exact .band ih (hi.enlarge h)

#print axioms Piece
#print axioms Height.enlarge
#print axioms Band.enlarge
#print axioms Standard.enlarge

end DefinableGradient.KP
