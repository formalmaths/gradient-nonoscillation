module

public import DefinableGradient.ExceptionalProfileOriginal
public import DefinableGradient.ScalarVelocity
public import DefinableGradient.Grid
public import DefinableGradient.WorkPrimitiveSum

/-! # The partition by signs of the velocity coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Cost
open Matrix OMinimal Formula Minimum Time NormalChart Blocks ScalarCounts

variable {d p : ℕ+} {S : OMinimal} {f : Point d → Point p}

/-- Lemma 3.37 (nri:debit, eq:s3-sign-pieces). The sign vector φ. -/
def vector (f : Point d → Point p) (x : Point d) : Fin p → SignValue :=
  signs (fun i ↦ f x i)

/-- Lemma 3.37 (nri:debit, eq:s3-sign-pieces). Take exactly the nonempty fibers. -/
def cells (f : Point d → Point p) : Set (Set (Point d)) :=
  (fun v ↦ vector f ⁻¹' {v}) '' range (vector f)

/-- Lemma 3.37 (nri:debit, eq:s3-sign-pieces). Definability of each sign fiber. -/
theorem fiber_def (hf : S.DefMap univ f) (v : Fin p → SignValue) :
    S.DefSet (vector f ⁻¹' {v}) := by
  have h : Test S (fun x : Point d ↦ ∃ y : Point p,
      (x ∈ (univ : Set (Point d)) ∧ y = f x) ∧ ∀ i, Real.sign (y i) = (v i).val) := by
    apply exists_point d.pos p.pos
    exact (graph hf (Nat.add_pos_left d.pos _) d.pos (first _ _) (second _ _)).conj
      (Test.all _ (fun i ↦ sign_test (second _ _ i) S (v i).val))
  apply iff_test h
  intro x
  constructor
  · rintro ⟨_,⟨_,rfl⟩,hh⟩
    exact show vector f x = v from funext fun i ↦ Subtype.ext (hh i)
  · intro hx
    change vector f x = v at hx
    subst v
    exact ⟨_,⟨mem_univ _,rfl⟩,fun _ ↦ rfl⟩

/-- Lemma 3.37 (nri:debit, eq:s3-sign-pieces). The definable finite partition 𝒜. -/
theorem partition (hf : S.DefMap univ f) :
    cells f ∈ Blocks.Part univ ∧ (cells f).Finite ∧ ∀ A ∈ cells f, S.DefSet A := by
  have := finite_sign
  refine ⟨⟨?_,?_⟩,(Set.toFinite (range (vector f))).image _,?_⟩
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨subset_univ _,x,rfl⟩
  · intro x _
    refine ⟨vector f ⁻¹' {vector f x},⟨⟨_,mem_range_self x,rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨⟨v,_,rfl⟩,hx⟩
    change vector f x = v at hx
    rw [hx]
  · rintro _ ⟨v,_,rfl⟩
    exact fiber_def hf v

#print axioms vector
#print axioms cells
#print axioms fiber_def
#print axioms partition

end DefinableGradient.Visits.Cost
