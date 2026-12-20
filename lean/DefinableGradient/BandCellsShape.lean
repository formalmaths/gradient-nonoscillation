module

public import DefinableGradient.BandCellsStripTopology

/-! # Open or lower-dimensional fibers of a fixed cylindrical cell -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts
variable {p m q : ℕ} {V : Set (Point (p + m))}
  {h : Fin q → Point (p + m) → ℝ}

/-- Lemma 3.24 (lem:band-cells). Hold the external parameters fixed
while taking the remaining coordinates in their original order. -/
def fiberAt (t : Point p) (V : Set (Point (p + m))) : Set (Point m) :=
  {y | concatenate t y ∈ V}

/-- Lemma 3.24 (lem:band-cells). Reassociate the appended scalar
with the final block. -/
theorem regroup_last (t : Point p) (y : Point m) (v : ℝ) :
    concatenate (concatenate t y) (singletonCoord v) =
      concatenate t (concatenate y (singletonCoord v)) :=
  PiLp.ext fun i ↦ congrFun (Fin.append_assoc t.ofLp y.ofLp (singletonCoord v).ofLp) i

/-- Lemma 3.24 (lem:band-cells). A section restricts to a section. -/
theorem section_fiber (t : Point p) (j : Fin q) :
    fiberAt (m := m + 1) t (stackSection V h j) =
      stackSection (fiberAt t V) (fun i y ↦ h i (concatenate t y)) j := by
  ext z
  obtain ⟨⟨y,v⟩,rfl⟩ := (splitHomeo m).surjective z
  change concatenate t (concatenate y (singletonCoord v)) ∈ stackSection V h j ↔
    concatenate y (singletonCoord v) ∈ _
  have e (d : ℕ) (x : Point d) : concatenate x (singletonCoord v) (Fin.last d) = v :=
    Fin.append_right _ _ (0 : Fin 1)
  rw [← regroup_last,in_section,in_section,fstCoord_concat,fstCoord_concat,e,e]
  rfl

/-- Lemma 3.24 (lem:band-cells). A band restricts to a band, with
the same adjacent heights and the original inequalities. -/
theorem strip_fiber (t : Point p) (k : Fin (q + 1)) :
    fiberAt (m := m + 1) t (stackBand V h k) =
      stackBand (fiberAt t V) (fun i y ↦ h i (concatenate t y)) k := by
  ext z
  obtain ⟨⟨y,v⟩,rfl⟩ := (splitHomeo m).surjective z
  change concatenate t (concatenate y (singletonCoord v)) ∈ stackBand V h k ↔
    concatenate y (singletonCoord v) ∈ _
  have e (d : ℕ) (x : Point d) : concatenate x (singletonCoord v) (Fin.last d) = v :=
    Fin.append_right _ _ (0 : Fin 1)
  rw [← regroup_last,in_strip,in_strip,fstCoord_concat,fstCoord_concat,e,e]
  rfl

/-- Lemma 3.24 (lem:band-cells, it:parameter-open-fiber). The sequence
of graph and interval coordinates of a cell is fixed. Thus either every
slice is open or every slice has dimension strictly smaller than m. -/
theorem fiber_shape {S : OMinimal} (hc : Cylinder S V) :
    (∀ t : Point p, IsOpen (fiberAt t V)) ∨
      ∀ t : Point p, interior (fiberAt t V) = ∅ := by
  induction m with
  | zero =>
    left
    intro t
    rcases (fiberAt t V).eq_empty_or_nonempty with h|h
    · rw [h]; exact isOpen_empty
    · rw [h.eq_univ]; exact isOpen_univ
  | succ m ih =>
    cases hc with
    | sectionCell base _ _ _ j =>
      right
      intro t
      rw [section_fiber]
      exact thin_section _
    | stripCell base _ hs _ k =>
      rcases ih base with ho|hi
      · left
        intro t
        rw [strip_fiber]
        apply open_strip (ho t)
        intro i
        have hct : Continuous (fun y : Point m ↦ concatenate t y) :=
          (unpack p m).symm.continuous.comp (continuous_const.prodMk continuous_id)
        exact (hs i).continuousOn.comp hct.continuousOn (fun _ hy ↦ hy)
      · right
        intro t
        rw [strip_fiber]
        exact thin_strip (hi t) _

#print axioms fiberAt
#print axioms regroup_last
#print axioms section_fiber
#print axioms strip_fiber
#print axioms fiber_shape

end DefinableGradient.Levels.BandCells
