module

public import DefinableGradient.BandCellsTraceTest

/-! # Quantification and substitution in the trace graph -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}

/-- Lemma 3.24 (lem:band-cells, eq:parameter-increments), all real
quantifiers in the one-sided limit test. -/
theorem trace_test (hkn : k.val ≤ n.val)
    (hf : S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L))
    (hb : ∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i))
    {d : ℕ} {t : Point d → Point p} {y : Point d → Point m} {a c w : Point d → ℝ}
    {z : Point d → Point k} (hd : 0 < d) (ht : Tuple t) (hy : Tuple y)
    (ha : Term a) (hc : Term c) (hw : Term w) (hz : Tuple z) :
    Test S (fun i ↦ traceAt L b (t i) (y i) (a i) (c i) (w i) (z i)) := by
  unfold traceAt
  apply all_reals hd
  refine Formula.both ((Formula.const 0).lt (second d 1 0) S) ?_
  apply exists_real (Nat.succ_pos _)
  refine ((Formula.const 0).lt (second (d+1) 1 0) S).conj ?_
  apply all_reals (Nat.succ_pos _)
  have hx := second (d+1+1) 1 0
  have hδ := (second (d+1) 1 0).lift 1
  have hu := hx.sub (((hw.lift 1).lift 1).lift 1)
  have hn := (Formula.const 0).sub hδ
  simp only [zero_sub] at hn
  refine Formula.both ((((((ha.lift 1).lift 1).lift 1).lt hx S).conj
      (hx.lt (((hc.lift 1).lift 1).lift 1) S)).conj ((hn.lt hu S).conj (hu.lt hδ S))) ?_
  exact ball_test hkn hf hb (Nat.succ_pos _) (((ht.lift 1).lift 1).lift 1)
    (((hy.lift 1).lift 1).lift 1) hx (((second d 1 0).lift 1).lift 1)
    (((hz.lift 1).lift 1).lift 1)

/-- Lemma 3.24 (lem:band-cells, eq:parameter-increments), substitute
the definable endpoints and retain every external parameter of the base. -/
theorem trace_graph (hkn : k.val ≤ n.val)
    (hf : S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L))
    (hb : ∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i))
    {V : Set (Point (p.val + m.val))} {α β w : Point (p.val + m.val) → ℝ}
    (ha : S.DefScalar V α) (hc : S.DefScalar V β) (hw : S.DefScalar V w)
    {d : ℕ} {x : Point d → Point (p.val + m.val)} {z : Point d → Point k}
    (hd : 0 < d) (hx : Tuple x) (hz : Tuple z) :
    Test S (fun i ↦ x i ∈ V ∧ traceAt L b (fstCoord p m (x i)) (last p m (x i))
      (α (x i)) (β (x i)) (w (x i)) (z i)) := by
  have hm := Nat.add_pos_left p.pos m.val
  have ht : Tuple (fun i ↦ fstCoord p m (x i)) := fun j ↦ hx (j.castAdd _)
  have hy : Tuple (fun i ↦ last p m (x i)) := fun j ↦ hx (j.natAdd _)
  have h : Test S (fun i ↦ ∃ a c e : ℝ, (x i ∈ V ∧ a = α (x i)) ∧
      (x i ∈ V ∧ c = β (x i)) ∧ (x i ∈ V ∧ e = w (x i)) ∧
      traceAt L b (fstCoord p m (x i)) (last p m (x i)) a c e (z i)) := by
    apply exists_real hd
    apply exists_real (Nat.succ_pos _)
    apply exists_real (Nat.succ_pos _)
    have hu := ((hx.lift 1).lift 1).lift 1
    have ha' := ((second d 1 0).lift 1).lift 1
    have hc' := (second (d+1) 1 0).lift 1
    have hw' := second (d+1+1) 1 0
    exact (scalar ha (Nat.succ_pos _) hm hu ha').conj
      ((scalar hc (Nat.succ_pos _) hm hu hc').conj ((scalar hw (Nat.succ_pos _) hm hu hw').conj
        (trace_test hkn hf hb (Nat.succ_pos _) (((ht.lift 1).lift 1).lift 1)
          (((hy.lift 1).lift 1).lift 1) ha' hc' hw' (((hz.lift 1).lift 1).lift 1))))
  apply iff_test h
  intro i
  exact ⟨by rintro ⟨_,_,_,⟨hi,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,he⟩; exact ⟨hi,he⟩,
    fun hi ↦ ⟨_,_,_,⟨hi.1,rfl⟩,⟨hi.1,rfl⟩,⟨hi.1,rfl⟩,hi.2⟩⟩

#print axioms trace_test
#print axioms trace_graph

end DefinableGradient.Levels.BandCells
