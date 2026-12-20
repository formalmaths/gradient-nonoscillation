module

public import DefinableGradient.ThresholdBuffer

/-! # The definable threshold section -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Threshold
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {a : Point C.m → ℝ} {W : Set (Point C.m)}
    {O : Set (Point (C.m + 1))} {f : Point (C.m + 1) → ℝ}
    {D G : Set ℝ} {Δ : ℝ → ℝ}

/-- Lemma 4.5 (nri:glorder:transfer, eq:threshold-section).
Evaluate f on the graph of a and set the result to zero off its
domain. Definability does not require any regularity at the join. -/
theorem section_def (hw : W ∈ C.baseFamily) (ha : a ∈ insert 0 C.accessed)
    (hO : O ∈ C.polarFamily) (hf : C.S.DefScalar O f) :
    ∃ φ : Point C.m → ℝ, C.S.DefScalar W φ ∧ ∀ b ∈ W,
      (concatenate b (singletonCoord (a b)) ∈ O → φ b = f (concatenate b (singletonCoord (a b)))) ∧
      (concatenate b (singletonCoord (a b)) ∉ O → φ b = 0) := by
  classical
  let Q := fun b r ↦ concatenate b (singletonCoord r) ∈ O
  let φ := fun b ↦ if Q b (a b) then f (concatenate b (singletonCoord (a b))) else 0
  refine ⟨φ,?_,fun _ _ ↦ ⟨fun h ↦ ite_eq_left h,fun h ↦ ite_eq_right h⟩⟩
  rcases Nat.eq_zero_or_pos C.m with hm|hm
  · have aux {m : ℕ} (hm : m = 0) {U : Set (Point m)} (g : Point m → Point 1) :
        C.S.DefMap U g := by
      subst m
      exact RankAux.point_def _ _ _
    exact aux hm _
  have had : C.S.DefScalar W a := by
    rcases mem_insert_iff.mp ha with rfl|ha
    · apply scalar_of_test
      exact ((first C.m 1).mem (Nat.succ_pos _) hm hw.2.1).conj
        ((second C.m 1 0).eq (Formula.const 0) C.S)
    exact C.S.defMap_subset hm one_pos ha.1.2 hw.2.1 hw.1
  let x := (first C.m 1).lift 1
  let r := second (C.m + 1) 1 0
  let y := (second C.m 1 0).lift 1
  have h := exists_real (Nat.succ_pos C.m) (P := fun z t ↦
    (fstCoord C.m 1 z ∈ W ∧ t = a (fstCoord C.m 1 z)) ∧
    ((Q (fstCoord C.m 1 z) t ∧ last C.m 1 z 0 = f (concatenate (fstCoord C.m 1 z)
      (singletonCoord t))) ∨ (¬ Q (fstCoord C.m 1 z) t ∧ last C.m 1 z 0 = 0)))
    ((ScalarCounts.value_test (Nat.succ_pos _) had x r).conj
      ((scalar hf (Nat.succ_pos _) (Nat.succ_pos _) (x.cat r.single) y).disj
        (((x.cat r.single).mem (Nat.succ_pos _) (Nat.succ_pos _) hO.2.1).neg.conj
          (y.eq (Formula.const 0) C.S))))
  apply scalar_of_test
  apply iff_test h
  intro z
  constructor
  · rintro ⟨_,⟨hx,rfl⟩,h⟩
    refine ⟨hx,?_⟩
    rcases h with ⟨h,h'⟩|⟨h,h'⟩
    · exact h'.trans (ite_eq_left h).symm
    exact h'.trans (ite_eq_right h).symm
  rintro ⟨hx,h⟩
  refine ⟨_,⟨hx,rfl⟩,?_⟩
  unfold φ at h
  split at h
  · exact .inl ⟨by assumption,h⟩
  exact .inr ⟨by assumption,h⟩

#print axioms section_def

end DefinableGradient.Excursions.Threshold
