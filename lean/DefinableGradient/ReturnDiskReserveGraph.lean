module

public import DefinableGradient.ReturnDiskReserve

/-! # Definability of the full-level reserve -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WorkOrder FrameCalc
variable (C : Levels.Comparison) {V : Set (Point C.m)} {n : ℕ+} {j : Point C.m → Point n}
local notation "𝓔" => (Set.ofPred (fun z ↦ z ∈ C.E ∧ z ∈ Set.prod V (Set.univ : Set ℝ)))

/-- Lemma 6.5 (lem:return-work, eq:return-reserve). The square root
of the two squared terms has a definable graph on the level range. -/
theorem reserve_def (hv : V ∈ C.T) (ho : IsOpen V)
    (hc : ContDiffOn ℝ 2 j V) (hd : C.S.DefMap V j) :
    Cap.DefGraph C.S (C.E ∩ (V ×ˢ univ)) (singletonCoord ∘ reserveValue C j) := by
  obtain ⟨ha, hA, hw⟩ := reserve_maps C hv ho hc hd
  have hN := Nat.succ_pos C.m.val
  have hh := binary_map hN one_pos C.k.pos ha hA concatenate (fun hu hv ↦ hu.cat hv)
  let P := fun (u : Point (1+C.k.val)) (v : Point n) ↦ singletonCoord
    (‖Formula.last 1 C.k u‖^2 + (fstCoord 1 C.k u 0)^2 * ‖v‖^2)
  have hP {l : ℕ} {u : Point l → Point (1+C.k.val)} {v : Point l → Point n}
      (hu : Tuple u) (hw' : Tuple v) : Tuple (fun z ↦ P (u z) (v z)) := by
    have hx : Term (fun z ↦ fstCoord 1 C.k (u z) 0) := hu ((0 : Fin 1).castAdd C.k.val)
    have hy : Tuple (fun z ↦ Formula.last 1 C.k (u z)) := fun i ↦ hu (i.natAdd 1)
    exact (hy.sq.add (hx.sq.mul hw'.sq)).single
  have hs := binary_map hN (Nat.add_pos_left one_pos _) n.pos hh hw P hP
  simp only [P, Function.comp_apply, fstCoord_concat, last_concat] at hs
  apply graph_iff.mpr
  exact Height.sqrt_def (S := C.S) (f := fun x ↦
    ‖C.Astar (readPair x)‖^2 + C.a (readPair x).1 ^ 2 *
      ‖fderiv ℝ j (readPair x).1 (toEuclideanLin (C.G (readPair x).1)⁻¹
        (C.qstar (readPair x)))‖^2) hs

#print axioms reserve_def

end DefinableGradient.Return.DiskWork
