module

public import DefinableGradient.VerticalLiftUpper

/-! # Definability of the clipped cut envelope -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Vertical
open Matrix OMinimal Formula Minimum NormalChart Time ScalarCounts

variable (C : Width) {p e : Point C.k} {H : ℝ} {E : Set (Point (C.m + 1))}
  {Y : Point C.m → ℝ → Point (C.m + 1)}
variable {O : Set (Point C.m)} {α : Point C.m → ℝ}

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-envelope), double the
supremum, with a cutoff at one. -/
def envelope (O : Set (Point C.m)) (α : Point C.m → ℝ) (H : ℝ) (y : Point C.m) :=
  min 1 (2 * sSup (values O α y ((H + 1) * C.a y)))

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-envelope), the adjoined zero
ensures a nonempty bounded set even if the ball misses O. -/
theorem sup_bounds (hb : ∀ y ∈ O, α y ∈ Icc 0 1) (y : Point C.m) (r : ℝ) :
    IsLUB (values O α y r) (sSup (values O α y r)) ∧ 0 ≤ sSup (values O α y r) := by
  have hh : BddAbove (values O α y r) := by
    refine ⟨1,?_⟩
    rintro _ (rfl | ⟨b,hb',rfl⟩)
    · exact zero_le_one
    · exact (hb _ hb'.2).2
  exact ⟨isLUB_csSup (insert_nonempty _ _) hh,le_csSup hh (mem_insert _ _)⟩

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-envelope), the envelope is
definable on the entire original base U and takes values in [0,1]. -/
theorem envelope_def (H : ℝ) (hd : C.S.DefScalar O α) (hb : ∀ y ∈ O, α y ∈ Icc 0 1) :
    C.S.DefScalar C.U (envelope C O α H) ∧ MapsTo (envelope C O α H) C.U (Icc 0 1) := by
  constructor
  · apply scalar_of_test
    let x := fstCoord C.m 1
    let v := fun w ↦ last C.m 1 w 0
    have h : Test C.S (fun w ↦ ∃ a u : ℝ, (x w ∈ C.U ∧ a = C.a (x w)) ∧
        IsLUB (values O α (x w) ((H + 1) * a)) u ∧
        ((1 ≤ 2 * u ∧ v w = 1) ∨ (2 * u ≤ 1 ∧ v w = 2 * u))) := by
      apply exists_real (Nat.succ_pos _)
      apply exists_real (Nat.succ_pos _)
      have hx := ((first C.m 1).lift 1).lift 1
      have ha := (second (C.m + 1) 1 0).lift 1
      have hu := second (C.m + 1 + 1) 1 0
      have hv := ((second C.m 1 0).lift 1).lift 1
      have h2 := (Formula.const 2).mul hu
      exact (scalar C.width.2.2 (Nat.succ_pos _) C.positiveDim hx ha).conj
        ((lub C.positiveDim hd (Nat.succ_pos _) hx ((Formula.const (H + 1)).mul ha) hu).conj
          ((((Formula.const 1).le h2 C.S).conj (hv.eq (Formula.const 1) C.S)).disj
            ((h2.le (Formula.const 1) C.S).conj (hv.eq h2 C.S))))
    apply iff_test h
    intro w
    have hh := (sup_bounds C hb (x w) ((H + 1) * C.a (x w))).1
    constructor
    · rintro ⟨_,u,⟨hx,rfl⟩,hl,he⟩
      refine ⟨hx,?_⟩
      change v w = min 1 (2 * sSup _)
      rw [← hl.unique hh]
      rcases he with he | he
      · rw [min_eq_left he.1]; exact he.2
      · rw [min_eq_right he.1]; exact he.2
    · rintro ⟨hw,he⟩
      refine ⟨_,_,⟨hw,rfl⟩,hh,?_⟩
      change v w = min 1 (2 * sSup (values O α (x w) ((H + 1) * C.a (x w)))) at he
      rcases le_total 1 (2 * sSup (values O α (x w) ((H + 1) * C.a (x w)))) with hl | hl
      · exact Or.inl ⟨hl,he.trans (min_eq_left hl)⟩
      · exact Or.inr ⟨hl,he.trans (min_eq_right hl)⟩
  · intro y _
    exact ⟨le_min zero_le_one (mul_nonneg (by norm_num) (sup_bounds C hb y _).2),min_le_left _ _⟩

#print axioms envelope
#print axioms sup_bounds
#print axioms envelope_def

end DefinableGradient.Visits.Vertical
