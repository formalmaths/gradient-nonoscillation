module

public import DefinableGradient.ReturnDiskComparison
public import DefinableGradient.ReturnHeightGraphMetric

/-! # The reserve on the selected full levels -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WorkOrder FrameCalc
variable (C : Levels.Comparison) {V : Set (Point C.m)} {n : ℕ+} {j : Point C.m → Point n}
local notation "𝓔" => (Set.ofPred (fun z ↦ z ∈ C.E ∧ z ∈ Set.prod V (Set.univ : Set ℝ)))

/-- Lemma 6.5 (lem:return-work, eq:return-reserve). The full-level
reserve evaluated on the actual minimizing profile. -/
def reserveValue (j : Point C.m → Point n) (z : Point C.m × ℝ) : ℝ :=
  Real.sqrt (‖C.Astar z‖^2 + C.a z.1 ^ 2 *
    ‖fderiv ℝ j z.1 (toEuclideanLin (C.G z.1)⁻¹ (C.qstar z))‖^2)

#print axioms reserveValue

/-- Lemma 6.5 (lem:return-work, eq:return-level). The level range over
the chosen open member, represented in joint Euclidean coordinates. -/
theorem levels_on (hv : V ∈ C.T) : C.S.DefSet (Cap.pair '' 𝓔) := by
  have h : Test C.S (fun x ↦ x ∈ Cap.pair '' C.E) := Choice.levels_def C.toLevel
  have hy := (first C.m 1).mem (Nat.succ_pos _) C.m.pos (C.family.members _ hv).2
  apply iff_test (Q := fun x ↦ x ∈ Cap.pair '' 𝓔) (h.conj hy)
  intro x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hx⟩
    rw [Cap.pair, fstCoord_concat] at hx
    exact ⟨z, ⟨hz, hx, mem_univ _⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.1, rfl⟩, by rw [Cap.pair, fstCoord_concat]; exact hz.2.1⟩

#print axioms levels_on

/-- Lemma 6.5 (lem:return-work, eq:return-reserve). Take the inverse
of G, act on the selected q, and apply Dj before taking the norm. -/
theorem reserve_maps (hv : V ∈ C.T) (ho : IsOpen V)
    (hc : ContDiffOn ℝ 2 j V) (hd : C.S.DefMap V j) :
    let Q := Cap.pair '' 𝓔
    let y := fstCoord C.m 1
    C.S.DefScalar Q (C.a ∘ y) ∧ C.S.DefMap Q (C.Astar ∘ readPair) ∧
    C.S.DefMap Q (fun z ↦ fderiv ℝ j (y z)
      (toEuclideanLin (C.G (y z))⁻¹ (C.qstar (readPair z)))) := by
  intro Q y
  have hQ := levels_on C hv
  have hy : C.S.DefMap Q y := base_projection C.toProfile hQ
  have hV : MapsTo y Q V := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [y, Cap.pair, fstCoord_concat] using hz.2.1
  have hu := hV.mono_right (C.family.members _ hv).1
  have hs : Q ⊆ Cap.pair '' C.E := image_mono (fun _ h ↦ h.1)
  have hq := C.S.defMap_subset (Nat.succ_pos _) C.m.pos
    (graph_iff.mp C.definitions.2.1) hQ hs
  refine ⟨RankAux.compose_def C.m.pos hy C.width.2.2 hu,
    C.S.defMap_subset (Nat.succ_pos _) C.k.pos (graph_iff.mp C.definitions.2.2.1) hQ hs, ?_⟩
  have hG : MDef C.S C.U C.G := C.metric.2.1
  have hi := hG.inv C.m.pos C.m.pos (fun x hx ↦ (C.metric.2.2.1 _ hx).2.det_pos.ne')
  have hI : MDef C.S Q (fun z ↦ (C.G (y z))⁻¹) := RankAux.compose_def C.m.pos hy hi hu
  have hj : MDef C.S Q (fun z ↦ jacobian j (y z)) :=
    RankAux.compose_def C.m.pos hy (RankAux.jacobian_def n.pos ho hd
      (hc.of_le (by norm_num))) hV
  have hw := action_def (Nat.succ_pos C.m.val) n.pos C.m.pos hj
    (action_def (Nat.succ_pos C.m.val) C.m.pos C.m.pos hI hq)
  simp only [jacobian, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe] at hw
  exact hw

#print axioms reserve_maps

end DefinableGradient.Return.DiskWork
