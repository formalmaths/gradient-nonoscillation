module

public import DefinableGradient.VisitWorkTrajectory
public import DefinableGradient.LevelChoiceOriginal

/-! # Level data on the restricted disk -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {O U E : Set (Point C.m)}
  {φ : Point C.m → Point p}

/-- Lemma 3.41 (lem:s3-work, eq:s3-work-choice). The closed profile disk
is a nonempty definable compactum. -/
theorem disk_data : C.Sdisk.Nonempty ∧ IsCompact C.Sdisk ∧ C.S.DefSet C.Sdisk := by
  rw [C.closedDisk]
  have hK := zero_le_one.trans C.hK
  refine ⟨⟨0,Metric.mem_closedBall_self hK⟩,isCompact_closedBall _ _,?_⟩
  apply iff_test ((identity C.k.val).sq.le (Formula.const (C.K ^ 2)) C.S)
  intro x
  rw [dist_zero_right,sq_le_sq₀ (norm_nonneg _) hK]

/-- Lemma 3.41 (lem:s3-work, eq:s3-work-choice). Instantiate Setting 3.20
over the common open base with Π = Id. The closure is taken at a fixed
base and energy, using the prescribed physical cost. -/
def level (hU : U ∈ C.family) (ho : IsOpen U) (hs : U ⊆ C.W) : Levels.Level :=
  let k := (metric C hU hs).2.2.2
  let h := energy C hU ho
  let DK := domain C U ∩ (U ×ˢ C.Sdisk)
  let fiber := fun y ↦ {u ∈ C.Sdisk | (y,u) ∈ DK}
  let q := fun z : Point C.m × Point C.k ↦ gradient (fun y ↦ C.H (y,z.2)) z.1
  let data := fun z ↦ (z.2,q z,vertical C z)
  { S := C.S
    m := ⟨C.m,C.positiveDim⟩
    k := C.k
    Λ := k.choose
    bound := k.choose_spec.1
    U := U
    base := ⟨ho,hU.2.1⟩
    K := C.Sdisk
    compact := disk_data C
    proj := fun _ ↦ 1
    projection := Or.inl (fun _ _ ↦ rfl)
    D := domain C U
    domain := ⟨fun _ hx ↦ ⟨hx.2.1,mem_univ _⟩,h.1,h.2.1⟩
    DK := DK
    restricted := rfl
    fiber := fiber
    fibers := fun _ _ ↦ rfl
    H := C.H
    energy := h.2.2
    a := C.a
    width := ⟨(C.width.1.of_le (by norm_num)).mono hU.1,
      fun _ hy ↦ C.width.2.1 _ (hU.1 hy),
      C.S.defMap_subset C.positiveDim one_pos C.width.2.2 hU.2.1 hU.1⟩
    G := C.G
    metric := ⟨(metric C hU hs).1,(metric C hU hs).2.1,(metric C hU hs).2.2.1,by
      intro y hy
      have hh := k.choose_spec.2 y hy
      exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans hh)
        ((le_add_of_nonneg_left (norm_nonneg _)).trans hh)⟩
    q := q
    A := vertical C
    derivatives := fun z _ ↦ ⟨rfl,by rw [Rotation.act_one]; rfl⟩
    E := {z | z.1 ∈ U ∧ ∃ u ∈ fiber z.1, C.H (z.1,u) = z.2}
    levels := rfl
    data := data
    triple := fun _ _ ↦ rfl
    fixed := fun z ↦ closure {r | r.1 ∈ C.Sdisk ∧
      ∃ u ∈ fiber z.1, C.H (z.1,u) = z.2 ∧ r = data (z.1,u)}
    fixedLevel := fun _ _ ↦ rfl
    F := fun y r ↦ ⟪r.2.1,toEuclideanLin (C.G y)⁻¹ r.2.1⟫ + ‖r.2.2‖ ^ 2
    cost := fun _ _ _ _ ↦ rfl }

#print axioms disk_data
#print axioms level

end DefinableGradient.Visits.DiskWork
