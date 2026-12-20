module

public import DefinableGradient.LevelChoiceCost
public import DefinableGradient.LevelChoiceCompact
public import DefinableGradient.LevelChoiceLex

/-! # Applying selection on compact sublevels -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Level)

/-- Lemma 3.21 (lem:level-choice), apply Lemma 3.19 to the prescribed
L and f. The compact sublevels pass to Euclidean coordinates by the
continuous concatenation map. -/
theorem select :
    ∃ Z : Point (C.m.val + 1) → Point (size C),
      C.S.DefMap (Cap.pair '' C.E) Z ∧ Selects (Cap.pair '' C.E) (L C) (cost C) Z ∧
      ∀ Y, C.S.DefMap (Cap.pair '' C.E) Y → Selects (Cap.pair '' C.E) (L C) (cost C) Y →
        EqOn Y Z (Cap.pair '' C.E) := by
  have hn : 0 < size C := Nat.add_pos_left C.k.pos _
  refine selection_on_compact_sublevel C.S ⟨_,Nat.succ_pos C.m.val⟩ ⟨_,hn⟩
    _ (levels_def C) (L C) ?_ (L_def C) (cost C) (cost_def C) ?_ ?_
  · intro x hx
    exact ⟨_,⟨_,hx.1,pair_read _⟩,_,mem_univ _,split_coords x⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,hp⟩ := (fixed_properties C hz).1
    exact ⟨triple p,(decode C z p).1.mpr ⟨hz,hp⟩⟩
  · rintro _ ⟨z,hz,rfl⟩ s
    have h := (compact C hz s).image (coordinates C.m C.k).symm.continuous
    refine (show {v : Point (size C) | concatenate (Cap.pair z) v ∈ L C ∧
      cost C (concatenate (Cap.pair z) v) ≤ s} = (coordinates C.m C.k).symm ''
      {p ∈ C.fixed z | C.F z.1 p ≤ s} from ?_).symm ▸ h
    ext v
    obtain ⟨p,rfl⟩ := (coordinates C.m C.k).symm.surjective v
    change (concatenate (Cap.pair z) (triple p) ∈ L C ∧
      cost C (concatenate (Cap.pair z) (triple p)) ≤ s) ↔ _
    rw [(decode C z p).1,(decode C z p).2]
    constructor
    · exact fun hp ↦ ⟨p,⟨hp.1.2,hp.2⟩,rfl⟩
    · rintro ⟨q,⟨hq,hf⟩,he⟩
      have : q = p := (coordinates C.m C.k).symm.injective he
      subst q
      exact ⟨⟨hz,hq⟩,hf⟩

#print axioms select

end DefinableGradient.Levels.Choice
