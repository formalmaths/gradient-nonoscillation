module

public import DefinableGradient.LiftRowsCandidates
public import DefinableGradient.RowsCells

/-! # A common smooth cell for the sample matrix and points -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

open FrameCalc Rows

/-- Lemma 4.11 (nri:pk:lift, eq:lift-select). Choose the same π on
a retained base, make the definable joint selection and take a smooth
open cell for the complete tuple. -/
theorem smooth_choice :
    let d := (C.m + 1)*(C.m + 1)
    ∃ U ∈ C.family, U ⊆ C.W ∧ IsOpen U ∧
      ∃ (π : Fin (C.m + 1) → Fin C.q) (u : Point C.m → Point (d+d)),
      C.S.DefMap U u ∧ ContDiffOn ℝ 1 u U ∧ ∀ b ∈ U, u b ∈ choices C π b := by
  intro d
  let p := C.m + 1
  have hp : 0 < p := Nat.succ_pos _
  have hd : 0 < d+d := Nat.add_pos_left (Nat.mul_pos hp hp) _
  have hm : 0 < C.m := C.positiveDim
  have ht := (clearance_original C.toWidth).1
  let V := fun π ↦ {b ∈ C.W | (choices C π b).Nonempty}
  have hs (π) : V π ⊆ C.U := fun _ h ↦ C.window.1.1 h.1
  have hv (π) : C.S.DefSet (V π) :=
    Test.conj (P := fun b ↦ b ∈ C.W) C.window.1.2.1
      (exists_point hm hd (P := fun b u ↦ u ∈ choices C π b) (choices_def C π))
  have hall (b) (hb : b ∈ C.W) : ∃ π, b ∈ V π := by
    have hu := C.window.1.1 hb
    obtain ⟨Y,π,υ,hυ,hY⟩ := half C hu
    let N : Mat p := fun l ↦ (υ l).ofLp
    refine ⟨π,hb,concatenate (flatten Y) (flatten N),?_⟩
    simp only [choices,mem_ofPred_eq,fstCoord_concat,last_concat,block,unflat_flatten]
    exact ⟨⟨hu,hY⟩,fun j ↦ ⟨hu,hυ j⟩⟩
  obtain ⟨π,hπ⟩ := finite_case ht C.window.1 hs hv hall
  obtain ⟨u,hu,hmem⟩ := (choices_def C π).choice hm hd (hv π) (fun _ h ↦ h.2)
  obtain ⟨U,hU,hsub,hdef,ho,_,hc⟩ := smooth_cell ht hπ hd hu
  exact ⟨U,hU,fun _ h ↦ (hsub h).1,ho,π,u,
    C.S.defMap_subset hm hd hu hdef hsub,hc.of_le (by norm_num),fun _ h ↦ hmem _ (hsub h)⟩

/-- Lemma 4.11 (nri:pk:lift, eq:lift-select). Extract a coordinate
block of the joint definable choice. -/
theorem read_block {d n : ℕ} (hd : 0 < d) {U : Set (Point C.m)}
    {u : Point C.m → Point d} (hu : C.S.DefMap U u) (j : Fin n → Fin d) :
    C.S.DefMap U (fun b ↦ toLp 2 (fun i ↦ u b (j i)) : Point C.m → Point n) := by
  let F : Point d → Point n := fun t ↦ toLp 2 (fun i ↦ t (j i))
  have hf : C.S.DefMap univ F := by
    apply map_of_test
    have h : Tuple (fun y ↦ F (fstCoord d n y)) := fun i ↦ first d n (j i)
    exact (Test.true_test C.S _).conj ((second d n).eq h C.S)
  exact RankAux.compose_def hd hu hf (fun _ _ ↦ mem_univ _)

#print axioms smooth_choice
#print axioms read_block

end DefinableGradient.Lift.Sample
