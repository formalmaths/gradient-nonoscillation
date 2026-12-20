module

public import DefinableGradient.LevelChoiceData

/-! # Definability of the family of fixed-level closures -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Level)

/-- Lemma 3.21 (lem:level-choice, eq:fixed-level-closure), closure
taken in the exact fiber, using the Euclidean norm on the ordered triple. -/
theorem closure_iff {z} (hz : z ∈ C.E) (p : Point (size C)) :
    coordinates C.m C.k p ∈ C.fixed z ↔
      ∀ η > (0 : ℝ), ∃ u : Point C.k, ∃ v : Point (size C),
        (((z.1, u) ∈ C.DK ∧ C.H (z.1, u) = z.2) ∧
          coordinates C.m C.k v = C.data (z.1, u)) ∧ ‖p - v‖ ^ 2 < η ^ 2 := by
  have hy := (attainable C hz).1
  let e := (coordinates C.m C.k).toHomeomorph
  change p ∈ e ⁻¹' C.fixed z ↔ _
  rw [C.fixedLevel z hz,e.preimage_closure,Metric.mem_closure_iff]
  constructor
  · intro h η hη
    obtain ⟨v,⟨_,u,hu,hr,hv⟩,hd⟩ := h η hη
    rw [C.fibers z.1 hy] at hu
    rw [dist_eq_norm] at hd
    exact ⟨u,v,⟨⟨hu.2,hr⟩,hv⟩,(sq_lt_sq₀ (norm_nonneg _) hη.le).mpr hd⟩
  · intro h η hη
    obtain ⟨u,v,⟨⟨hu,hr⟩,hv⟩,hd⟩ := h η hη
    have hu' := hu
    rw [C.restricted] at hu'
    refine ⟨v,⟨?_,u,?_,hr,hv⟩,?_⟩
    · change (coordinates C.m C.k v).1 ∈ C.K
      rw [hv,C.triple _ hu]
      exact hu'.2.2
    · rw [C.fibers _ hy]
      exact ⟨hu'.2.2,hu⟩
    · rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hη.le).mp hd

/-- Lemma 3.21 (lem:level-choice), definability of the joint set L,
by the quantified distance test at fixed y and E. -/
theorem L_def : C.S.DefSet (L C) := by
  let m := C.m.val
  let k := C.k.val
  let l := size C
  let n := m+1+l
  let t := fstCoord (m+1) l
  let y := fun i ↦ fstCoord m 1 (t i)
  let r := fun i ↦ last m 1 (t i) 0
  let p := last (m+1) l
  have hn : 0 < n := Nat.add_pos_left (Nat.succ_pos _) _
  have hl : 0 < l := Nat.add_pos_left C.k.pos _
  have ht : Tuple t := first _ _
  have hy : Tuple y := fun i ↦ ht (i.castAdd 1)
  have hr : Term r := ht ((0 : Fin 1).natAdd m)
  have hp : Tuple p := second _ _
  have h : Test C.S (fun i ↦ ∀ η > (0 : ℝ), ∃ u : Point k, ∃ v : Point l,
      (((y i,u) ∈ C.DK ∧ C.H (y i,u) = r i) ∧
        coordinates C.m C.k v = C.data (y i,u)) ∧ ‖p i - v‖ ^ 2 < η ^ 2) := by
    apply all_reals hn
    apply Formula.both ((Formula.const 0).lt (second n 1 0) C.S)
    apply exists_point (Nat.succ_pos _) C.k.pos
    apply exists_point (Nat.add_pos_left (Nat.succ_pos _) _) hl
    exact (data_test C (Nat.add_pos_right _ hl) (((hy.lift 1).lift k).lift l)
      ((second (n+1) k).lift l) (second _ _) (((hr.lift 1).lift k).lift l)).conj
      ((((((hp.lift 1).lift k).lift l).sub (second _ _)).sq).lt
        (((second n 1 0).lift k).lift l).sq C.S)
  apply iff_test ((ht.mem hn (Nat.succ_pos _) (levels_def C)).conj h)
  intro i
  have he : t i ∈ Cap.pair '' C.E ↔ readPair (t i) ∈ C.E := by
    constructor
    · rintro ⟨z,hz,he⟩
      rw [← he,read_pair]
      exact hz
    · exact fun hz ↦ ⟨_,hz,pair_read _⟩
  rw [he]
  exact and_congr_right fun hz ↦ (closure_iff C hz (p i)).symm

#print axioms closure_iff
#print axioms L_def

end DefinableGradient.Levels.Choice
