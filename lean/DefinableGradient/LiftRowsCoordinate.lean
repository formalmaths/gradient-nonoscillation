module

public import DefinableGradient.LiftRowsHadamard

/-! # The first p sample rows have determinant equal to the height -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

/-- Lemma 4.11 (nri:pk:lift). The first p observations differentiate
to the coordinate projections on the whole open O. -/
theorem coord_derivative (hz : z ∈ C.O) (j : Fin (C.m + 1)) :
    dObs C.f (j.castLE C.leQ) z = EuclideanSpace.proj j := by
  let L : Point (C.m + 1) →L[ℝ] ℝ := EuclideanSpace.proj j
  apply HasFDerivAt.fderiv
  refine (L.hasFDerivAt (x := z)).congr_of_eventuallyEq ?_
  filter_upwards [C.obsDomain.2.2.1.mem_nhds hz] with w hw
  exact C.coordsFirst w hw j

/-- Lemma 4.11 (nri:pk:lift). The matrix formed by the first p
unweighted functionals at a common sample. -/
def coordinateMatrix (z : Point (C.m + 1)) : Mat (C.m + 1) :=
  fun i ↦ ((toDual ℝ _).symm (functional C (i.castLE C.leQ) z)).ofLp

/-- Lemma 4.11 (nri:pk:lift). In the first m columns the sample term
vanishes. The last column is z. -/
theorem coordinate_entry (hz : z ∈ C.O) (i j : Fin (C.m + 1)) :
    coordinateMatrix C z i j =
      if j = Fin.last C.m then z i else if i = j then 1 else 0 := by
  let e := EuclideanSpace.basisFun (Fin (C.m + 1)) ℝ
  unfold coordinateMatrix
  rw [Rows.coordinates,action,coord_derivative C hz]
  have ht (j k) : e j k = if k = j then 1 else 0 := by
    simp [e,EuclideanSpace.basisFun_apply,EuclideanSpace.single,PiLp.single_apply,eq_comm]
  change (horizontal (base (e j)) + Lift.last (e j) • z : Point (C.m + 1)) i = _
  by_cases h : j = Fin.last C.m
  · subst j
    have hb : base (e (Fin.last C.m)) = 0 := by
      ext k
      change e _ k.castSucc = 0
      rw [ht,ite_eq_right (Fin.castSucc_lt_last k).ne]
    have hs : Lift.last (e (Fin.last C.m)) = 1 := by rw [Lift.last,ht,ite_eq_left rfl]
    rw [hb,hs,map_zero,zero_add,one_smul,ite_eq_left rfl]
  have hs : Lift.last (e j) = 0 := by rw [Lift.last,ht,ite_eq_right (Ne.symm h)]
  have hb : horizontal (base (e j)) = e j := by
    have he : pair (base (e j)) (Lift.last (e j)) = e j :=
      (splitHomeo C.m).apply_symm_apply _
    rw [hs] at he
    exact he
  rw [hb,hs,zero_smul,add_zero,ite_eq_right h,ht]

/-- Lemma 4.11 (nri:pk:lift). The determinant of the sample matrix is
the strictly positive last coordinate. -/
theorem coordinate_det (hz : z ∈ C.O) :
    (coordinateMatrix C z).det = Lift.last z ∧ 0 < Lift.last z := by
  have h : (coordinateMatrix C z).IsUpperTriangular := by
    intro i j hj
    have hji : j < i := hj
    rw [coordinate_entry C hz,ite_eq_right (hji.trans_le (Fin.le_last i)).ne,ite_eq_right hji.ne']
  refine ⟨?_,(C.obsDomain.1 hz).2⟩
  rw [det_of_isUpperTriangular h,Fin.prod_univ_castSucc]
  simp [coordinate_entry C hz,Lift.last]

#print axioms coord_derivative
#print axioms coordinateMatrix
#print axioms coordinate_entry
#print axioms coordinate_det

end DefinableGradient.Lift.Sample
