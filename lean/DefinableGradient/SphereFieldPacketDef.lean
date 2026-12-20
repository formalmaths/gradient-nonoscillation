module

public import DefinableGradient.SphereFieldPolar
public import DefinableGradient.DiskMetricWeight

/-! # The polar radius and observation packet -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-metric). The radius
function and the exclusion of the origin on the full polar domain. -/
theorem radius_data :
    ContDiffOn ℝ 2 L.a C.polarDomain ∧ (∀ y ∈ C.polarDomain, 0 < L.a y) ∧
    C.S.DefScalar C.polarDomain L.a ∧ ∀ y ∈ C.polarDomain, y ≠ 0 := by
  refine ⟨(EuclideanSpace.proj (Fin.last C.m) : Point (C.m + 1) →L[ℝ] ℝ).contDiff.contDiffOn.congr
    (fun _ h ↦ L.radius _ h),
    fun _ h ↦ (show (0 : ℝ) < _ from h.2).trans_eq (L.radius _ h).symm,?_,?_⟩
  · apply scalar_of_test
    apply iff_test (((first (C.m + 1) 1).mem (Nat.succ_pos _) (Nat.succ_pos _)
      (PolarTests.domain_data C).2).conj
      ((second (C.m + 1) 1 0).eq (first (C.m + 1) 1 (Fin.last C.m)) C.S))
    intro x
    apply and_congr_right
    intro h
    rw [L.radius _ h]
  rintro _ h rfl
  exact (lt_irrefl (0 : ℝ)) h.2

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Use the
semialgebraic weight in Lemma 2.11 and test the two packet blocks
in their given order, even when the base is a point. -/
theorem packet_def : C.S.DefMap C.polarDomain L.ψ := by
  let m := C.m + 1
  let d := (C.m + C.k.val) * C.k.val
  let q : ℕ+ := ⟨m,Nat.succ_pos _⟩
  have hm : 0 < m := q.pos
  have hd : 0 < d := Nat.mul_pos (dim C.m C.k).pos C.k.pos
  have hrad : C.S.DefMap C.polarDomain (fun y ↦ ‖y‖ ^ ((C.β : ℝ)-1) • y) := by
    have hv : C.polarDomain ⊆ Weight.V q := fun _ h ↦ (radius_data C L).2.2.2 _ h
    have h := C.S.defMap_subset hm hm (Weight.psi_definable C.S q C.β C.flow.hβ)
      (PolarTests.domain_data C).2 hv
    rw [Weight.extend_psi] at h
    exact h
  have hn := Nat.add_pos_left hm (d+m)
  have hu : Tuple (fun x ↦ fstCoord d m (last m (d+m) x)) :=
    fun i ↦ second m (d+m) (i.castAdd m)
  have hv : Tuple (fun x ↦ last d m (last m (d+m) x)) :=
    fun i ↦ second m (d+m) (i.natAdd d)
  have hb : Tuple (fun x ↦ fstCoord C.m 1 (fstCoord m (d+m) x)) :=
    fun i ↦ first m (d+m) (i.castAdd 1)
  apply map_of_test
  apply iff_test ((InverseGraph.map_test hn hd C.frame.2 hb hu).conj
    (graph hrad hn hm (first _ _) hv))
  intro x
  constructor
  · rintro ⟨⟨_,h₁⟩,hy,h₂⟩
    refine ⟨hy,(split_coords (n := d) (m := m) _).symm.trans ?_⟩
    rw [h₁,h₂,L.packet _ hy]
    rfl
  rintro ⟨hy,h⟩
  rw [L.packet _ hy] at h
  erw [h,fstCoord_concat,last_concat]
  exact ⟨⟨hy.1,rfl⟩,hy,rfl⟩

#print axioms radius_data
#print axioms packet_def

end DefinableGradient.Polar.Comparison
