module

public import DefinableGradient.CapEndGraph
public import DefinableGradient.BandCellsRefine
public import DefinableGradient.FiberDiscard
public import DefinableGradient.GenericSmooth

/-! # Open smooth cells for the endpoint argument -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Endpoint
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp
variable {j l : ℕ+} {S : OMinimal} {O : Set (Point j)}
    {b w : ℝ} {G : Point j × ℝ → Point l} {A : Point j → Point l} {y : Point j}
open Levels.Choice
variable {Δ τ : Point j → ℝ}


/-- Lemma 5.3 (lem:cap-extension). Keep the open parts in a definable
C² cylindrical partition. Remove the closures of all exceptional parts
at once, using the dimension bound for each cell minus its interior. -/
theorem open_cells (ho : IsOpen O) (hd : S.DefSet O) {n : ℕ} (hn : 0 < n)
    {f : Point j → Point n} (hf : S.DefMap O f) :
    ∃ V, Generic.Good S O V ∧ ContDiffOn ℝ 2 f V := by
  obtain ⟨F,hF,hp,h⟩ := Levels.BandCells.trace_partition hn hd
    (f := fun _ : Unit ↦ f) (fun _ ↦ hf)
  have : Finite F := hF.to_subtype
  have hs : dimension (O \ O) < (j.val : EReal) :=
    Boundary.small_of_interior _ (by simp)
  let E := fun i : F ↦ i.val \ interior i.val
  have he (i : F) : S.DefSet (E i) :=
    let hv := (h _ i.property).1
    S.difference hv (S.interior_def hv)
  obtain ⟨hV,_⟩ := Unary.discard_exceptions ho (Subset.refl O) ho hd hs E he
    (fun i ↦ dimension_diff_interior_lt (m := j) i.val)
  refine ⟨_,hV,fun y hy ↦ ?_⟩
  obtain ⟨X,⟨hx,hyx⟩,_⟩ := hp.2 y hy.1
  have hi : y ∈ interior X := by
    by_contra hn
    exact hy.2 (mem_iUnion.mpr ⟨⟨X,hx⟩,subset_closure (show y ∈ X \ interior X from ⟨hyx,hn⟩)⟩)
  exact (((h X hx).2.2 ()).contDiffAt (mem_interior_iff_mem_nhds.mp hi)).contDiffWithinAt

/-- Lemma 5.3 (lem:cap-extension). The scalar cases Δ and τ only
require the continuity part of the conclusion on the open cells. -/
theorem continuous_cells (ho : IsOpen O) (hd : S.DefSet O) (h : S.DefScalar O Δ) :
    ∃ V, Generic.Good S O V ∧ ContinuousOn Δ V := by
  obtain ⟨V,hv,hc⟩ := open_cells ho hd one_pos h
  have hs : ContDiffOn ℝ 2 Δ V :=
    (EuclideanSpace.proj (0 : Fin 1) : Point 1 →L[ℝ] ℝ).contDiff.comp_contDiffOn hc
  exact ⟨V,hv,hs.continuousOn⟩

#print axioms open_cells
#print axioms continuous_cells

end DefinableGradient.Cap.Endpoint
