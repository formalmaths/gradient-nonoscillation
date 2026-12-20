module

public import DefinableGradient.LevelChoiceTranslate
public import DefinableGradient.LevelChoiceSelect

/-! # Selection at a fixed base and energy -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels
open Matrix OMinimal Formula Minimum

/-- Lemma 3.21 (lem:level-choice), a minimizer at fixed base and
energy, unique as a function on the attainable levels. -/
theorem level_choice_original : LevelChoiceStatement := by
  intro C
  obtain ⟨Z,hdef,hsel,hu⟩ := Choice.select C
  let f := fun z : Point C.m × ℝ ↦ Choice.coordinates C.m C.k (Z (Cap.pair z))
  have he (z) (_ : z ∈ C.E) : Z (Cap.pair z) = triple (f z) :=
    (Choice.triple_read _).symm
  refine ⟨f,(Choice.minimizes_iff C f Z he).mpr ⟨hdef,hsel⟩,?_⟩
  intro g hg
  let Y := fun x : Point (C.m.val + 1) ↦ triple (g (Choice.readPair x))
  have he' (z) (_ : z ∈ C.E) : Y (Cap.pair z) = triple (g z) := by
    rw [show Y (Cap.pair z) = triple (g (Choice.readPair (Cap.pair z))) from rfl,
      Choice.read_pair]
  obtain ⟨hY,hY'⟩ := (Choice.minimizes_iff C g Y he').mp hg
  intro z hz
  have hh := hu Y hY hY' (mem_image_of_mem Cap.pair hz)
  rw [he' z hz,he z hz] at hh
  simpa only [Choice.read_triple] using congrArg (Choice.coordinates C.m C.k) hh

#print axioms level_choice_original

end DefinableGradient.Levels
