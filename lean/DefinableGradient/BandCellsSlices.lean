module

public import DefinableGradient.BandCellsIncrements

/-! # Full-dimensional slices at every external parameter -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}

/-- Lemma 3.24 (lem:band-cells, it:parameter-open-fiber), the fixed-t
section used in the Lean statement. -/
def slice (U : Set (Point m)) (W : Set (Point p × Point m)) (t : Point p) :=
  {y ∈ U | (t,y) ∈ W}

/-- Lemma 3.24 (lem:band-cells, it:parameter-def), each section is
definable, including at exceptional parameter values. -/
theorem slice_def {U : Set (Point m)} {W : Set (Point p × Point m)}
    (hu : S.DefSet U) (hw : S.DefSet (joint '' W)) (t : Point p) :
    S.DefSet (slice U W t) := by
  have ht : Tuple (fun _ : Point m ↦ t) := fun i ↦ Formula.const (t i)
  have hU : Test S (fun y ↦ y ∈ U) := hu
  apply iff_test (hU.conj ((ht.cat (Formula.identity m.val)).mem m.pos
    (Nat.add_pos_left p.pos m.val) hw))
  intro y
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨v,x⟩,hx,he⟩
    have hh := congrArg (unpack p m) he
    simp only [joint,unpack_cat] at hh
    exact hh ▸ hx
  · exact fun hx ↦ mem_image_of_mem joint hx

/-- Lemma 3.24 (lem:band-cells), the selected cells are exactly those
having a full-dimensional fiber at some external parameter. -/
def full (T : Set (Point p)) (U : Set (Point m)) (F : Set (Set (Point p × Point m))) :=
  {W ∈ F | ∃ t ∈ T, dimension (slice U W t) = (m.val : EReal)}

/-- Lemma 3.24 (lem:band-cells, it:parameter-open-fiber), use the
constancy of the dimension of nonempty fibers of a cylindrical cell. -/
theorem slice_open {T : Set (Point p)} {U : Set (Point m)}
    {F : Set (Set (Point p × Point m))} {W : Set (Point p × Point m)} (hw : W ∈ full T U F)
    (hc : ∀ t ∈ T, ∀ u ∈ T, (slice U W t).Nonempty → (slice U W u).Nonempty →
      dimension (slice U W t) = dimension (slice U W u))
    (ho : ∀ t ∈ T, dimension (slice U W t) = (m.val : EReal) → IsOpen (slice U W t))
    (t) (ht : t ∈ T) : IsOpen (slice U W t) := by
  obtain ⟨_,u,hu,he⟩ := hw
  by_cases h : (slice U W t).Nonempty
  · have hn : (slice U W u).Nonempty := by
      by_contra! hh
      have hs := Boundary.small_of_interior (slice U W u) (by rw [hh,interior_empty])
      exact hs.ne he
    exact ho t ht ((hc t ht u hu h hn).trans he)
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact isOpen_empty

#print axioms slice
#print axioms slice_def
#print axioms full
#print axioms slice_open

end DefinableGradient.Levels.BandCells
