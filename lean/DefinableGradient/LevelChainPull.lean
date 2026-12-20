module

public import DefinableGradient.LevelChoiceOriginal
public import DefinableGradient.FiberDifferentiation
public import DefinableGradient.CoverSectionChoice

/-! # Definable substitution in the selected profile -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.ChainRule
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Profile) {p : ℕ+} {O : Set (Point p)}
  {Y : Point p → Point C.m} {f : Point p → ℝ} {b : Point p → Point C.m × ℝ}

/-- Lemma 3.23 (lem:level-chain), b is definable in the base and
energy coordinates. -/
theorem parameter_def (hY : C.S.DefMap O Y) (hf : C.S.DefScalar O f)
    (hb : ∀ z ∈ O, b z = (Y z, f z)) : C.S.DefMap O (Cap.pair ∘ b) := by
  let m := C.m.val
  let n := p.val + (m+1)
  have hn : 0 < n := Nat.add_pos_left p.pos _
  have ht := second p.val (m+1)
  let t := last p.val (m+1)
  have hu : Tuple (fun i ↦ fstCoord m 1 (t i)) := fun j ↦ ht (j.castAdd _)
  have hv : Term (fun i ↦ last m 1 (t i) 0) := ht ((0 : Fin 1).natAdd m)
  apply map_of_test
  apply iff_test ((graph hY hn p.pos (first _ _) hu).conj (scalar hf hn p.pos (first _ _) hv))
  intro i
  simp only [Function.comp_apply]
  constructor
  · rintro ⟨⟨hz,hy⟩,_,he⟩
    refine ⟨hz,?_⟩
    rw [hb _ hz,← hy,← he]
    exact (Choice.pair_read (t i)).symm
  · rintro ⟨hz,he⟩
    rw [hb _ hz] at he
    dsimp only [t]
    rw [he,Cap.pair,fstCoord_concat,last_concat]
    exact ⟨⟨hz,rfl⟩,hz,rfl⟩

/-- Lemma 3.23 (lem:level-chain), substitution in the restricted
graphs of the selected point and of the minimizing triple. -/
theorem selected_def {n : ℕ} {g : Point C.m × ℝ → Point n}
    (hg : Cap.DefGraph C.S C.E g) (hd : C.S.DefMap O (Cap.pair ∘ b)) (hb : MapsTo b O C.E) :
    C.S.DefMap O (g ∘ b) := by
  have ht : C.S.DefMap (Cap.pair '' C.E) (g ∘ Choice.readPair) := by
    unfold OMinimal.DefMap
    rw [image_image]
    simp only [Function.comp_apply,Choice.read_pair]
    exact hg
  have h := RankAux.compose_def (Nat.succ_pos C.m.val) hd ht
    (fun _ hz ↦ mem_image_of_mem _ (hb hz))
  simpa only [Function.comp_def,Choice.read_pair] using h

#print axioms parameter_def
#print axioms selected_def

end DefinableGradient.Levels.ChainRule
