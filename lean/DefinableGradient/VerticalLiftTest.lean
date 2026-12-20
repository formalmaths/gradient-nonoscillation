module

public import DefinableGradient.Visits
public import DefinableGradient.ClearanceOriginal
public import DefinableGradient.ScalarCylinders
public import DefinableGradient.JetRow

/-! # The vertical definable test and its parameter type -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Vertical
open Matrix OMinimal Formula Minimum NormalChart Time ScalarCounts

variable (C : Width) {p e : Point C.k} {H : ℝ} {E : Set (Point (C.m + 1))}
  {Y : Point C.m → ℝ → Point (C.m + 1)}

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cuts), use the finite choice
argument on a definable test and its relative complement. This supplies
the complete type on J needed for selecting the open base of a stack. -/
theorem complete : CompleteOpenType C.S C.J C.𝓓 C.J C.B := by
  intro A ha
  let P : Set (Set (Point C.m)) := {C.U ∩ A,C.U \ A}
  have hs (D) (hd : D ∈ P) : D ⊆ C.U ∧ C.S.DefSet D := by
    rcases (show D = C.U ∩ A ∨ D = C.U \ A by simpa [P] using hd) with rfl | rfl
    · exact ⟨inter_subset_left,Test.conj C.base.2 ha⟩
    · exact ⟨sdiff_subset,C.S.difference C.base.2 ha⟩
  have hdim : dimension (C.U \ ⋃₀ P) < (C.m : EReal) := by
    have he : C.U \ ⋃₀ P = ∅ := by
      ext y
      simp [P]
    rw [he,dimension_empty,← EReal.coe_natCast]
    exact EReal.bot_lt_coe _
  obtain ⟨D,hD,hd⟩ := finite_choice C P (by simp [P]) (fun _ h ↦ (hs _ h).1)
    (fun _ h ↦ (hs _ h).2) hdim
  constructor
  · rcases (show D = C.U ∩ A ∨ D = C.U \ A by simpa [P] using hD) with rfl | rfl
    · exact Or.inl (C.time.upward hd.2.2
        (fun _ h ↦ ⟨C.time.domain C.visits.1 h.1,h.2.2⟩) inter_subset_left)
    · exact Or.inr (C.time.upward hd.2.2
        (fun _ h ↦ ⟨C.time.domain C.visits.1 h.1,fun hh ↦ h.2.2 hh.2⟩) sdiff_subset)
  · intro h
    refine C.time.upward (C.time.inter C.visits.1 ((C.complete _ ha).2 h)) ?_ sdiff_subset
    exact fun _ ht ↦ ⟨ht.2.1,fun h' ↦ ht.2.2 ⟨ht.1,h'.2⟩⟩

/-- Lemma 3.33 (lem:s3-lift, eq:s3-lift, eq:s3-cuts), the test in
the new coordinate s. Include the upper endpoint to make one a cut.
Zero is inserted by the ordered sections construction. -/
theorem test (hd : C.S.DefSet E) (hY : ∀ b ∈ C.U, ∀ s, Y b s = concatenate b
      (singletonCoord (⟪e, C.h b⟫ + C.a b * (⟪e, p⟫ + s)))) :
    ∃ A : Set (Point (C.m + 1)), C.S.DefSet A ∧ ∀ y ∈ C.U, ∀ s,
      concatenate y (singletonCoord s) ∈ A ↔ s = 1 ∨ (s ∈ Ioo (0 : ℝ) 1 ∧ Y y s ∈ E) := by
  let x := fstCoord C.m 1
  let s := fun u : Point (C.m + 1) ↦ u (Fin.last C.m)
  let Q := fun u ↦ ∃ w : Point C.k, ∃ a : ℝ,
    (x u ∈ C.U ∧ w = C.h (x u)) ∧ (x u ∈ C.U ∧ a = C.a (x u)) ∧
    concatenate (x u) (singletonCoord (⟪e,w⟫ + a * (⟪e,p⟫ + s u))) ∈ E
  have hQ : Test C.S Q := by
    apply exists_point (Nat.succ_pos _) C.k.pos
    apply exists_real (Nat.add_pos_right _ C.k.pos)
    have hx := ((first C.m 1).lift C.k.val).lift 1
    have hw := (second (C.m + 1) C.k.val).lift 1
    have ha := second (C.m + 1 + C.k.val) 1 0
    have ht := ((coord (Fin.last C.m)).lift C.k.val).lift 1
    have he : Tuple (fun _ : Point (C.m + 1 + C.k.val + 1) ↦ e) :=
      fun i ↦ Formula.const (e i)
    exact (graph C.graph.2.1 (Nat.succ_pos _) C.positiveDim hx hw).conj
      ((scalar C.width.2.2 (Nat.succ_pos _) C.positiveDim hx ha).conj
        ((hx.cat ((ProfileJet.inner_term he hw).add
          (ha.mul ((Formula.const ⟪e,p⟫).add ht))).single).mem
          (Nat.succ_pos _) (Nat.succ_pos _) hd))
  let A := {u | s u = 1 ∨ (s u ∈ Ioo 0 1 ∧ Q u)}
  have hv := coord (Fin.last C.m)
  refine ⟨A,(hv.eq (Formula.const 1) C.S).disj ((hv.inSet C.S (convex_Ioo _ _)).conj hQ),?_⟩
  intro y hy t
  have he : s (concatenate y (singletonCoord t)) = t :=
    Fin.append_right _ _ (0 : Fin 1)
  simp only [A,Q,mem_ofPred_eq,he,x,fstCoord_concat,hy,true_and,hY y hy]
  simp

#print axioms complete
#print axioms test

end DefinableGradient.Visits.Vertical
