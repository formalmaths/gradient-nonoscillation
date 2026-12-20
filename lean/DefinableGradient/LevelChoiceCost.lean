module

public import DefinableGradient.LevelChoiceClosure

/-! # Definability of the fixed-level objective -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Level) {n : ℕ}

/-- Lemma 3.21 (lem:level-choice), the graph of the inverse on U,
using the polynomial adjugate test for the positive definite G. -/
theorem inverse_test {y : Point n → Point C.m}
    {w : Point n → Point (C.m.val * C.m.val)} (hn : 0 < n) (hy : Tuple y) (hw : Tuple w) :
    Test C.S (fun i ↦ y i ∈ C.U ∧ w i = flatten (C.G (y i))⁻¹) := by
  let m := C.m.val
  have hG : C.S.DefMap C.U (fun x ↦ flatten (C.G x)) := C.metric.2.1
  have ht : Test C.S (fun i ↦ ∃ v : Point (m*m),
      (y i ∈ C.U ∧ v = flatten (C.G (y i))) ∧
      (unflat m m v).det ≠ 0 ∧ w i = flatten (unflat m m v)⁻¹) := by
    apply exists_point hn (Nat.mul_pos C.m.pos C.m.pos)
    exact (graph hG (Nat.add_pos_left hn _) C.m.pos (hy.lift _) (second _ _)).conj
      (ProfileJet.cramer_test C.S (FrameCalc.Terms.unpack (second n (m*m))) (hw.lift _))
  apply iff_test ht
  intro i
  constructor
  · rintro ⟨_,⟨hi,rfl⟩,_,he⟩
    rw [unflat_flatten] at he
    exact ⟨hi,he⟩
  · rintro ⟨hi,he⟩
    refine ⟨_,⟨hi,rfl⟩,?_⟩
    rw [unflat_flatten]
    exact ⟨(C.metric.2.2.1 _ hi).2.det_pos.ne',he⟩

/-- Lemma 3.21 (lem:level-choice), graph of the quadratic objective
restricted to L, with no conditions on the values of F outside its domain. -/
theorem cost_test {x : Point n → Point (C.m.val + 1 + size C)} {r : Point n → ℝ}
    (hn : 0 < n) (hx : Tuple x) (hr : Term r) :
    Test C.S (fun i ↦ x i ∈ L C ∧ r i = cost C (x i)) := by
  let m := C.m.val
  let d := size C
  let z := fun i ↦ readPair (fstCoord (m+1) d (x i))
  let p := fun i ↦ coordinates C.m C.k (last (m+1) d (x i))
  have hy : Tuple (fun i ↦ (z i).1) := fun j ↦ hx ((j.castAdd 1).castAdd d)
  have hp : Tuple (fun i ↦ last (m+1) d (x i)) := fun j ↦ hx (j.natAdd _)
  obtain ⟨_,hb,hc⟩ := blocks (m := C.m.val) (k := C.k.val) hp
  have ht : Test C.S (fun i ↦ ∃ w : Point (m*m),
      ((z i).1 ∈ C.U ∧ w = flatten (C.G (z i).1)⁻¹) ∧
      r i = ⟪(p i).2.1,toEuclideanLin (unflat m m w) (p i).2.1⟫ + ‖(p i).2.2‖^2) := by
    apply exists_point hn (Nat.mul_pos C.m.pos C.m.pos)
    exact (inverse_test C (Nat.add_pos_left hn _) (hy.lift _) (second _ _)).conj
      ((hr.lift _).eq ((ProfileJet.inner_term (hb.lift _)
        (action_terms (second _ _) (hb.lift _))).add (hc.lift _).sq) C.S)
  apply iff_test ((hx.mem hn (Nat.add_pos_left (Nat.succ_pos _) _) (L_def C)).conj ht)
  intro i
  apply and_congr_right
  intro hi
  have h : z i ∈ C.E ∧ p i ∈ C.fixed (z i) := hi
  have hU := (attainable C h.1).1
  change _ ↔ r i = C.F (z i).1 (p i)
  rw [C.cost _ hU _ ((fixed_properties C h.1).2.1 _ h.2)]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,he⟩
    rwa [unflat_flatten] at he
  · exact fun he ↦ ⟨_,⟨hU,rfl⟩,by rw [unflat_flatten]; exact he⟩

/-- Lemma 3.21 (lem:level-choice), f is definable on L. -/
theorem cost_def : C.S.DefScalar (L C) (cost C) :=
  scalar_of_test (cost_test C (Nat.succ_pos _) (first _ _) (second _ _ 0))

#print axioms inverse_test
#print axioms cost_test
#print axioms cost_def

end DefinableGradient.Levels.Choice
