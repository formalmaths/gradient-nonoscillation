module

public import DefinableGradient.BandCellsShape

/-! # The first smooth cylindrical decomposition in the energy coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks

variable {S : OMinimal} {d q : ℕ} {ι : Type} [Finite ι]
  {U : Set (Point d)} {A : ι → Set (Point (d + 1))} {h : Fin q → Point d → ℝ}

/-- Lemma 3.24 (lem:band-cells). Restrict an included cell to a
refined base. The disjoint case only contributes an empty restriction. -/
theorem restrict_cell {n : ℕ} {D C B : Set (Point d)} {f : Point d → Point n}
    (hc : C ⊆ D ∨ Disjoint C D) (hf : C ⊆ D → ContDiffOn ℝ 2 f C)
    (hb : B ⊆ C) (hd : B ⊆ D) : ContDiffOn ℝ 2 f B := by
  rcases hc with hi|hi
  · exact (hf hi).mono hb
  · rw [show B = ∅ from eq_empty_iff_forall_notMem.mpr
      fun _ hx ↦ disjoint_left.mp hi (hb hx) (hd hx)]
    exact contDiffOn_empty

/-- Lemma 3.24 (lem:band-cells). Refine the earlier
coordinates of the smooth stack to obtain the projected cylindrical
partition with compatible C² graph cells and interval cells. -/
theorem energy_stacks {n : ℕ} {D : Set (Point (d + 1))} {f : Point (d + 1) → Point n}
    (hd : 0 < d) (hn : 0 < n) (hu : S.DefSet U) (ha : ∀ i, S.DefSet (A i))
    (hD : S.DefSet D) (hf : S.DefMap D f) :
    ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition U F ∧
      ∀ V ∈ F, S.DefSet V ∧ Cylinder S V ∧ ∃ (q : ℕ) (h : Fin q → Point d → ℝ),
        (∀ i, S.DefScalar univ (h i)) ∧ (∀ i, ContDiffOn ℝ 2 (h i) V) ∧
        (∀ x ∈ V, StrictMono (fun i ↦ h i x)) ∧ StackCompatible V h D ∧
        (∀ i, StackCompatible V h (A i)) ∧
        (∀ j, stackSection V h j ⊆ D → ContDiffOn ℝ 2 f (stackSection V h j)) ∧
        ∀ k, stackBand V h k ⊆ D → ContDiffOn ℝ 2 f (stackBand V h k) := by
  obtain ⟨F,hF,hp,h⟩ := smooth_stacks hd hn hu ha hD hf
  obtain ⟨G,hG,hg,hc⟩ := cylindrical_refinement hF hp (fun V hv ↦ (h V hv).1)
  refine ⟨G,hG,hg,?_⟩
  intro W hw
  obtain ⟨hwdef,hwc,V,hv,hs⟩ := hc W hw
  obtain ⟨_,q,h,hh,hr,ho,hL,hA,hg,hb⟩ := h V hv
  refine ⟨hwdef,hwc,q,h,hh,fun i ↦ (hr i).mono hs,fun x hx ↦ ho x (hs hx),
    hL.restrict hs,fun i ↦ (hA i).restrict hs,?_,?_⟩
  · exact fun j ↦ restrict_cell (hL.1 j) (hg j) (image_mono hs)
  · intro k
    apply restrict_cell (hL.2 k) (hb k)
    rintro _ ⟨x,hx,v,ht,rfl⟩
    exact ⟨x,hs hx,v,ht,rfl⟩

#print axioms restrict_cell
#print axioms energy_stacks

end DefinableGradient.Levels.BandCells
