module

public import DefinableGradient.LiftRowsChoice

/-! # A definable continuously differentiable sample matrix -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

open FrameCalc Rows

/-- Lemma 4.11 (nri:pk:lift, eq:lift-select). Recover Y and the
sample functions from the single smooth definable selection. -/
theorem selection :
    ∃ U ∈ C.family, U ⊆ C.W ∧ IsOpen U ∧
      ∃ (π : Fin (C.m + 1) → Fin C.q) (Y : Point C.m → Mat (C.m + 1))
        (υ : Fin (C.m + 1) → Point C.m → Point (C.m + 1)),
      C.S.DefMap U (flatten ∘ Y) ∧ ContDiffOn ℝ 1 Y U ∧
      (∀ j, C.S.DefMap U (υ j) ∧ ContDiffOn ℝ 1 (υ j) U ∧ MapsTo (υ j) U C.O) ∧
      ∀ b ∈ U, (∀ j, toLp 2 (Y b j) = weighted C b (π j) (υ j b)) ∧
        maximumDet C b ≤ 2 * |(Y b).det| ∧ 0 < maximumDet C b := by
  let p := C.m + 1
  let d := p*p
  have hp : 0 < p := Nat.succ_pos _
  have hd : 0 < d+d := Nat.add_pos_left (Nat.mul_pos hp hp) _
  obtain ⟨U,hU,hs,ho,π,u,hu,hc,h⟩ := smooth_choice C
  let Y := fun b ↦ unflat p p (fstCoord d d (u b))
  let υ := fun j b ↦ block (r := p) (n := p) (Formula.last d d (u b)) j
  refine ⟨U,hU,hs,ho,π,Y,υ,?_,?_,?_,?_⟩
  · have he : flatten ∘ Y = fstCoord d d ∘ u := funext fun _ ↦ flatten_decode _
    rw [he]
    exact read_block C hd hu (fun i : Fin d ↦ i.castAdd d)
  · exact (FrameSmooth.readMatrix p p).contDiff.comp_contDiffOn
      ((unpack d d).contDiff.fst.comp_contDiffOn hc)
  · intro j
    let idx := fun i : Fin p ↦ (finProdFinEquiv (j,i)).natAdd d
    refine ⟨read_block C hd hu idx,contDiffOn_euclidean.mpr (fun i ↦
      contDiffOn_euclidean.mp hc (idx i)),fun b hb ↦ ((h b hb).2 j).2.1⟩
  intro b hb
  have hh := h b hb
  exact ⟨fun j ↦ (hh.2 j).2.2,hh.1.2,(positive C hh.1.1).2⟩

#print axioms selection

end DefinableGradient.Lift.Sample
