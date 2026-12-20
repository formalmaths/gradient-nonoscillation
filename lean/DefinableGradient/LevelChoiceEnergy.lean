module

public import DefinableGradient.LevelChoiceCoordinates
public import DefinableGradient.RowsHorizontal
public import DefinableGradient.QuadraticFieldSplit

/-! # Attainable energies and the two gradient blocks -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Level)

/-- Lemma 3.21 (lem:level-choice), scalar graph on the open domain D
and the graph of the full gradient in the same coordinates. -/
theorem energy_def :
    C.S.DefScalar (Rows.packed C.D) (C.H ∘ unpack C.m C.k) ∧
    C.S.DefMap (Rows.packed C.D) (gradient (C.H ∘ unpack C.m C.k)) := by
  have hg : DefPairMap C.S C.D (singletonCoord ∘ C.H) := C.energy.2.2
  have hf : C.S.DefScalar (Rows.packed C.D) (C.H ∘ unpack C.m C.k) := Rows.packed_def hg
  refine ⟨hf,gradient_def C.S (n := ⟨_,Nat.add_pos_left C.m.pos C.k.val⟩)
    (C.domain.2.1.preimage (unpack C.m C.k).continuous) ?_ hf⟩
  exact C.energy.1.comp (unpack C.m C.k).contDiff.contDiffOn (fun _ hx ↦ hx)

/-- Lemma 3.21 (lem:level-choice), the two blocks are precisely
the partial gradients appearing in eq:full-derivatives. -/
theorem energy_split {y : Point C.m} {u : Point C.k} (h : (y, u) ∈ C.D) :
    let g := gradient (C.H ∘ unpack C.m C.k) (concatenate y u)
    gradient (fun b ↦ C.H (b, u)) y = fstCoord C.m C.k g ∧
    gradient (fun v ↦ C.H (y, v)) u = last C.m C.k g := by
  have ht : DifferentiableAt ℝ C.H (unpack C.m C.k (concatenate y u)) := by
    rw [unpack_cat]
    exact (C.energy.1.contDiffAt (C.domain.2.1.mem_nhds h)).differentiableAt one_ne_zero
  simpa only [Function.comp_apply,unpack_cat] using
    Barrier.grad_split (b := y) (y := u)
      (ht.comp _ (unpack C.m C.k).differentiableAt)

variable {n : ℕ} {y : Point n → Point C.m} {u : Point n → Point C.k} {r : Point n → ℝ}

/-- Lemma 3.21 (lem:level-choice), test attainment by a specified
u with both domain restrictions. -/
theorem level_test (hn : 0 < n) (hy : Tuple y) (hu : Tuple u) (hr : Term r) :
    Test C.S (fun i ↦ (y i, u i) ∈ C.DK ∧ C.H (y i, u i) = r i) := by
  apply iff_test ((scalar (energy_def C).1 hn (Nat.add_pos_left C.m.pos _)
    (hy.cat hu) hr).conj ((hy.mem hn C.m.pos C.base.2).conj (hu.mem hn C.k.pos C.compact.2.2)))
  intro i
  simp only [Rows.packed,mem_preimage,Function.comp_apply,unpack_cat,
    C.restricted,mem_inter_iff,mem_prod]
  exact ⟨fun h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2.symm⟩,fun h ↦ ⟨⟨h.1.1,h.2.symm⟩,h.1.2⟩⟩

/-- Lemma 3.21 (lem:level-choice), the attainable domain 𝓔. -/
theorem levels_def : C.S.DefSet (Cap.pair '' C.E) := by
  let m := C.m.val
  have h : Test C.S (fun x : Point (m+1) ↦ ∃ u : Point C.k,
      (fstCoord m 1 x,u) ∈ C.DK ∧ C.H (fstCoord m 1 x,u) = last m 1 x 0) := by
    apply exists_point (Nat.succ_pos _) C.k.pos
    exact level_test C (Nat.add_pos_right _ C.k.pos) ((first m 1).lift _)
      (second _ _) ((second m 1 0).lift _)
  apply iff_test h
  intro x
  constructor
  · rintro ⟨u,hu,hr⟩
    have hu' := hu
    rw [C.restricted] at hu'
    refine ⟨readPair x,?_,pair_read x⟩
    rw [C.levels]
    refine ⟨hu'.2.1,u,?_,hr⟩
    rw [C.fibers (readPair x).1 hu'.2.1]
    exact ⟨hu'.2.2,hu⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hy,u,hu,hr⟩ := attainable C hz
    rw [C.fibers _ hy] at hu
    simp only [Cap.pair,fstCoord_concat,last_concat]
    exact ⟨u,hu.2,hr⟩

#print axioms energy_def
#print axioms energy_split
#print axioms level_test
#print axioms levels_def

end DefinableGradient.Levels.Choice
