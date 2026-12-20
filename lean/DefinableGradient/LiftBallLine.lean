module

public import DefinableGradient.LiftBallTriangle

/-! # Differentiating the triangular transition along the coordinate segment -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}
    {E : Point C.m → Mat (C.m + 1)} {l : Fin C.m} {i' j : Fin (C.m + 1)}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-transition-derivative).
The coordinate segment γ inside the unit width ball. -/
def segment (b : Point C.m) (l : Fin C.m) (t : ℝ) :=
  b + (t * C.a b) • (EuclideanSpace.single l 1 : Point C.m)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-transition-derivative). Segment
inclusion including both endpoints. -/
theorem segment_in (hb : b ∈ C.U) (l : Fin C.m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    segment C b l t ∈ Metric.closedBall b (C.a b) := by
  have ha := C.width.2.1 b hb
  rw [Metric.mem_closedBall,dist_eq_norm,segment,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (mul_nonneg ht.1 ha.le),← EuclideanSpace.basisFun_apply,
    OrthonormalBasis.norm_eq_one,mul_one]
  exact mul_le_of_le_one_left ha.le ht.2

/-- Lemma 4.11 (nri:pk:lift, eq:lift-transition-derivative).
Chain rule before evaluating one matrix entry. -/
theorem transition_deriv (E : Point C.m → Mat (C.m + 1)) (b : Point C.m) (l : Fin C.m)
    {t : ℝ} (hc : c = segment C b l t) (hp : 0 < C.a c)
    (hu : IsUnit (E c).det) (he : DifferentiableAt ℝ E c) :
    HasDerivAt (fun r ↦ transition C E b (segment C b l r))
      ((C.a b / C.a c) • (delta C E l c * transition C E b c)) t := by
  have hs : HasDerivAt (segment C b l) (C.a b • EuclideanSpace.single l 1) t := by
    simpa only [one_mul,segment] using! (((hasDerivAt_id' t).mul_const (C.a b)).smul_const
      (EuclideanSpace.single l (1 : ℝ))).const_add b
  have h := (he.hasFDerivAt.comp_hasDerivAt_of_eq t hs hc).mul_const (E b)⁻¹
  refine h.congr_deriv ?_
  rw [map_smul,delta,transition,smul_mul_assoc,smul_mul_assoc,smul_smul,
    div_mul_cancel₀ _ hp.ne',Matrix.mul_assoc,← Matrix.mul_assoc (E c)⁻¹,
    nonsing_inv_mul _ hu,Matrix.one_mul]

/-- Lemma 4.11 (nri:pk:lift, eq:lift-transition-derivative).
Triangularity restricts the sum to i≤k≤j. -/
theorem entry_deriv (E : Point C.m → Mat (C.m + 1)) (b : Point C.m) (l : Fin C.m)
    {t : ℝ} (hc : c = segment C b l t) (hp : 0 < C.a c)
    (hu : IsUnit (E c).det) (he : DifferentiableAt ℝ E c)
    (hd : (delta C E l c).IsUpperTriangular) (ht : (transition C E b c).IsUpperTriangular)
    (i j : Fin (C.m + 1)) :
    HasDerivAt (fun r ↦ transition C E b (segment C b l r) i j)
      ((C.a b / C.a c) * ∑ k ∈ Finset.Icc i j, delta C E l c i k * transition C E b c k j) t := by
  have h := (readEntry i j).hasFDerivAt.comp_hasDerivAt t (transition_deriv C E b l hc hp hu he)
  refine h.congr_deriv ?_
  change (C.a b / C.a c) * (delta C E l c * transition C E b c) i j = _
  rw [Matrix.mul_apply]
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  by_cases h : i ≤ k
  · rw [ht (lt_of_not_ge (fun h' ↦ hk (Finset.mem_Icc.mpr ⟨h,h'⟩))),mul_zero]
  rw [hd (lt_of_not_ge h),zero_mul]

#print axioms segment
#print axioms segment_in
#print axioms transition_deriv
#print axioms entry_deriv

end DefinableGradient.Lift.Sample
