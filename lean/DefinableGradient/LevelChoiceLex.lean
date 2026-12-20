module

public import DefinableGradient.LevelChoiceCoordinates

/-! # The cost followed by the lexicographic tie break -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

/-- Lemma 3.21 (lem:level-choice), the comparison in 3.19
is precisely Definition 3.18 with the scalar cost first. -/
theorem lex_iff {n : ℕ} (a b : ℝ) (x y : Point n) :
    ProfileLex (concatenate (singletonCoord a) x) (concatenate (singletonCoord b) y) ↔
      PairLe a x b y := by
  have left (t : ℝ) (v : Point n) (i : Fin 1) :
      concatenate (singletonCoord t) v (i.castAdd n) = t := Fin.append_left _ _ _
  have right (t : ℝ) (v : Point n) (i : Fin n) :
      concatenate (singletonCoord t) v (i.natAdd 1) = v i := Fin.append_right _ _ _
  let j := (0 : Fin 1).castAdd n
  have hj (i : Fin n) : j < i.natAdd 1 := by
    change 0 < 1 + i.val
    omega
  have hl (i k : Fin n) : k.natAdd 1 < i.natAdd 1 ↔ k < i :=
    Nat.add_lt_add_iff_left
  constructor
  · rintro (he | ⟨i,hi,h⟩)
    · have ha := congrArg (fstCoord 1 n) he
      have hv := congrArg (last 1 n) he
      rw [fstCoord_concat,fstCoord_concat] at ha
      rw [last_concat,last_concat] at hv
      exact Or.inr ⟨congrArg (fun v : Point 1 ↦ v 0) ha,Or.inl hv⟩
    · cases i using Fin.addCases with
      | left i => rw [left,left] at hi; exact Or.inl hi
      | right i =>
        have ha := h _ (hj i)
        dsimp only [j] at ha
        rw [left,left] at ha
        rw [right,right] at hi
        refine Or.inr ⟨ha,Or.inr ⟨i,hi,fun k hk ↦ ?_⟩⟩
        simpa only [right] using h _ ((hl i k).mpr hk)
  · rintro (h | ⟨rfl,he | ⟨i,hi,h⟩⟩)
    · refine Or.inr ⟨j,?_,fun k hk ↦ ?_⟩
      · simpa only [j,left] using h
      · exact (Nat.not_lt_zero k.val hk).elim
    · rw [he]
      exact Or.inl rfl
    · refine Or.inr ⟨i.natAdd 1,by simpa only [right] using hi,?_⟩
      intro k hk
      cases k using Fin.addCases with
      | left k => rw [left,left]
      | right k => rw [right,right]; exact h k ((hl i k).mp hk)

#print axioms lex_iff

end DefinableGradient.Levels.Choice
