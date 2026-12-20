module

public import DefinableGradient.LiftRowsCoordinate

/-! # A positive supremum and samples within a factor of two -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

/-- Lemma 4.11 (nri:pk:lift). A point of the annulus, using 3.8 for
nonemptiness of W and the given formula for the ratio. -/
theorem sample_exists : C.O.Nonempty := by
  obtain ⟨b,hb⟩ := (clearance_original C.toWidth).1.member_nonempty C.window.1
  have hU := C.window.1.1 hb
  have ha := C.width.2.1 b hU
  let z := pair b ((3/5) * C.a b)
  obtain ⟨he,hs⟩ := Annulus.projections b ((3/5) * C.a b)
  have hp : Lift.last z ∈ Ioi 0 := hs.symm ▸ mul_pos (by norm_num) ha
  have hq : C.u z = 3/5 := by
    erw [C.ratio z ⟨he.symm ▸ hU,hp⟩,show base z = b from he,show Lift.last z = _ from hs]
    field_simp
  refine ⟨z,C.obsDomain.2.2.2.2 ?_⟩
  rw [C.annulus_eq]
  exact ⟨⟨he.symm ▸ hb,hp⟩,show C.u z ∈ Icc _ _ by rw [hq]; norm_num⟩

/-- Lemma 4.11 (nri:pk:lift). The matrix of weighted coordinate rows
has positive determinant, so the supremum is strictly positive. -/
theorem positive (hb : b ∈ C.U) :
    (matrices C b).Nonempty ∧ 0 < maximumDet C b := by
  obtain ⟨z,hz⟩ := sample_exists C
  let w := fun j ↦ weight C b (Fin.castLE C.leQ j) z
  let A := coordinateMatrix C z
  let M := Matrix.of (fun i j ↦ w i * A i j)
  have hM : M ∈ matrices C b := fun j ↦ ⟨_,z,hz,
    show toLp 2 (M j) = weighted C b (j.castLE C.leQ) z by rfl⟩
  have hm : 0 < M.det := by
    rw [show M.det = (∏ i, w i) * A.det from det_mul_column w A]
    have h := coordinate_det C hz
    exact mul_pos (Finset.prod_pos (fun _ _ ↦ (weight_bounds C hb _ z).1.1))
      (h.2.trans_eq h.1.symm)
  exact ⟨⟨M,hM⟩,(abs_pos.mpr hm.ne').trans_le
    (le_csSup (det_bdd C hb) (mem_image_of_mem (fun Y ↦ |Y.det|) hM))⟩

/-- Lemma 4.11 (nri:pk:lift, eq:lift-select). A tuple attaining at least
half the supremum, retaining a witness for the index and point of each row. -/
theorem half (hb : b ∈ C.U) :
    ∃ Y : Mat (C.m + 1), ∃ (π : Fin (C.m + 1) → Fin C.q)
      (υ : Fin (C.m + 1) → Point (C.m + 1)),
      (∀ j, υ j ∈ C.O ∧ toLp 2 (Y j) = weighted C b (π j) (υ j)) ∧
      maximumDet C b ≤ 2 * |Y.det| := by
  obtain ⟨hne,hp⟩ := positive C hb
  obtain ⟨_,⟨Y,hY,rfl⟩,h⟩ := exists_lt_of_lt_csSup (hne.image (fun Y ↦ |Y.det|))
    (half_lt_self hp)
  change maximumDet C b / 2 < |Y.det| at h
  choose π υ hυ he using (show ∀ j, ∃ i, ∃ z ∈ C.O, toLp 2 (Y j) = weighted C b i z from hY)
  exact ⟨Y,π,υ,fun j ↦ ⟨hυ j,he j⟩,by linarith⟩

#print axioms sample_exists
#print axioms positive
#print axioms half

end DefinableGradient.Lift.Sample
