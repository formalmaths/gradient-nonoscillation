module

public import DefinableGradient.BandCellsPartition

/-! # Simultaneous ordered sections over all parameter values -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks

variable {S : OMinimal} {d q : ℕ} {ι : Type} [Finite ι]
  {U : Set (Point d)} {A : ι → Set (Point (d + 1))} {h : Fin q → Point d → ℝ}

/-- Lemma 3.24 (lem:band-cells, eq:parameter-cylinders). Collect all
vertical boundaries in one definable family, without dropping any parameter. -/
def boundaries (A : ι → Set (Point (d + 1))) (x : Point d) :=
  ⋃ i, frontier {v : ℝ | concatenate x (singletonCoord v) ∈ A i}

/-- Lemma 3.24 (lem:band-cells). The external decomposition theorem's
uniform finiteness step for the union of the frontiers. -/
theorem boundary_fibers (ha : ∀ i, S.DefSet (A i)) :
    ScalarFamily S (boundaries A) ∧ (∀ x, (boundaries A x).Finite) ∧
      ∃ N : ℕ, ∀ x, (boundaries A x).ncard ≤ N := by
  have h (i : ι) : ScalarFamily S (fun x ↦ {v : ℝ | concatenate x (singletonCoord v) ∈ A i}) :=
    ((first d 1).cat (coord (Fin.last d)).single).mem (Nat.succ_pos _) (Nat.succ_pos _) (ha i)
  have hb : ScalarFamily S (boundaries A) := by
    apply iff_test (Test.ex (fun i z ↦ z (Fin.last d) ∈
      frontier {v : ℝ | concatenate (fstCoord d 1 z) (singletonCoord v) ∈ A i})
      (fun i ↦ (h i).fiber_frontier))
    intro z
    exact mem_iUnion.symm
  have hf (x) : (boundaries A x).Finite := finite_iUnion fun i ↦ (h i).fiber_frontier_finite x
  exact ⟨hb,hf,WorkPrimitive.finite_uniform S d _ hb hf⟩

/-- Lemma 3.24 (lem:band-cells). Finite definable partition by the
number of boundaries, with strictly ordered definable sections. The list
can have length zero, so no dummy heights are required. -/
theorem frontier_sections (hd : 0 < d) (hu : S.DefSet U) (ha : ∀ i, S.DefSet (A i)) :
    ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition U F ∧
      ∀ V ∈ F, S.DefSet V ∧ ∃ (q : ℕ) (h : Fin q → Point d → ℝ),
        (∀ i, S.DefScalar univ (h i)) ∧
        ∀ x ∈ V, StrictMono (fun i ↦ h i x) ∧ range (fun i ↦ h i x) = boundaries A x := by
  obtain ⟨hb,hf,N,hN⟩ := boundary_fibers ha
  let count := fun x ↦ (⟨(boundaries A x).ncard,Nat.lt_succ_of_le (hN x)⟩ : Fin (N+1))
  obtain ⟨F,hF,hp,h⟩ := finite_parts U count
  refine ⟨F,hF,hp,?_⟩
  intro V hv
  obtain ⟨j,rfl⟩ := h V hv
  obtain ⟨hc,g,hg,he⟩ := cardinality_sections hd hb hf j.val
  refine ⟨?_,j.val,g,hg,fun x hx ↦ he x (congrArg Fin.val hx.2)⟩
  exact iff_test ((show Test S (fun x ↦ x ∈ U) from hu).conj
    (show Test S (fun x ↦ (boundaries A x).ncard = j.val) from hc))
    (fun _ ↦ and_congr_right fun _ ↦ ⟨fun e ↦ Fin.ext e,fun e ↦ congrArg Fin.val e⟩)

#print axioms boundaries
#print axioms boundary_fibers
#print axioms frontier_sections

end DefinableGradient.Levels.BandCells
