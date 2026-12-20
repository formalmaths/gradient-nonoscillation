module

public import DefinableGradient.ComparisonCancel

/-! # Ordinary derivative bound for every row -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace Sample
variable (C : DataLift) {b c w : Point C.m} {y z v : Point (C.m + 1)}
    {G : Set (Point C.m)} {Λ : ℝ}
    {E : Point C.m → Mat (C.m + 1)} {L : Point (C.m + 1) → Mat (C.m + 1)}
    {j : Fin (C.m + 1)}

/-- Lemma 4.12 (nri:rows, eq:lift-ordinary). Sum the partial derivatives
with the coordinates of the test vector and apply Cauchy–Schwarz. -/
theorem directional (hj : Jet C G E L) (hy : y ∈ C.annulus) (hb : base y ∈ G)
    (w : Point C.m) :
    Lift.last y * ‖fderiv ℝ E (base y) w * (E (base y))⁻¹‖ ≤ Real.sqrt C.m * ‖w‖ * C.K := by
  let e := EuclideanSpace.basisFun (Fin C.m) ℝ
  let D := fderiv ℝ E (base y)
  let A := (E (base y))⁻¹
  have ha := annular C hy
  have hs : 0 < Lift.last y := ha.2.1.2
  have hK : 0 ≤ C.K := by unfold DataLift.K; positivity
  have hp (i : Fin C.m) : Lift.last y * ‖D (e i) * A‖ ≤ C.K := by
    rw [show e i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply _ _ _]
    exact (mul_le_mul_of_nonneg_right ha.2.2.2.1 (norm_nonneg _)).trans (hj y hy hb i).2
  have he : D w = ∑ i, w i • D (e i) := by
    simpa only [map_sum,map_smul,e,EuclideanSpace.basisFun_repr] using
      (congrArg D (e.sum_repr w)).symm
  have hsum : ∑ i, |w i| ≤ Real.sqrt C.m * ‖w‖ := by
    simpa [EuclideanSpace.norm_eq,Real.norm_eq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin C.m ↦ 1) (fun i ↦ |w i|)
  change Lift.last y * ‖D w * A‖ ≤ _
  rw [he,Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hs.le).trans ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum hK)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [smul_mul_assoc,norm_smul,Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)

/-- Lemma 4.12 (nri:rows, eq:lift-ordinary). Evaluate the cancellation in
row j and estimate its two terms. -/
theorem ordinary (hG : G ∈ C.family) (ho : IsOpen G)
    (hc : ContDiffOn ℝ 1 E G) (hdet : ∀ x ∈ G, 0 < (E x).det)
    (hL : ∀ x ∈ cylinder G (Ioi 0), L x = E (base x) * C.proj x)
    (hj : Jet C G E L) (hy : y ∈ C.annulus) (hb : base y ∈ G)
    (v z : Point (C.m + 1)) (j : Fin (C.m + 1)) :
    |Lift.last y * fderiv ℝ (fun x ↦ row L j x v) y z + Lift.last v * row L j y z| ≤
      (1 + Real.sqrt C.m * C.K) * ‖z‖ * ‖toEuclideanLin (L y) v‖ := by
  obtain ⟨hd,he⟩ := cancellation C hG ho hc hdet hL hy hb v z
  let T := fderiv ℝ E (base y) (base z) * (E (base y))⁻¹
  let V := toEuclideanLin (L y) v
  have hs : 0 < Lift.last y := (annular C hy).2.1.2
  have hK : 0 ≤ C.K := by unfold DataLift.K; positivity
  have hz : ‖base z‖ ≤ ‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),split_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hl : |Lift.last z| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le z _
  let F := fun x ↦ toEuclideanLin (L x) v
  have hder : fderiv ℝ (fun x ↦ row L j x v) y z = fderiv ℝ F y z j :=
    FrameWeighted.D_coord hd z j
  have hh := congrArg (fun x : Point (C.m + 1) ↦ x j) he
  change Lift.last y * fderiv ℝ F y z j + Lift.last v * row L j y z =
    (Lift.last y • toEuclideanLin T V + Lift.last z • V) j at hh
  rw [hder,hh,← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.le,Real.norm_eq_abs]
  have ht : ‖toEuclideanLin T V‖ ≤ ‖T‖ * ‖V‖ := Freezing.action le_rfl V
  have h₁ : Lift.last y * ‖T‖ ≤ Real.sqrt C.m * ‖z‖ * C.K :=
    (directional C hj hy hb (base z)).trans (by gcongr)
  refine (add_le_add (mul_le_mul_of_nonneg_left ht hs.le)
    (mul_le_mul_of_nonneg_right hl (norm_nonneg V))).trans ?_
  rw [← mul_assoc]
  refine (add_le_add_left (mul_le_mul_of_nonneg_right h₁ (norm_nonneg V)) _).trans_eq ?_
  change _ = (1 + Real.sqrt C.m * C.K) * ‖z‖ * ‖V‖
  ring

#print axioms directional
#print axioms ordinary

end DefinableGradient.Lift.Comparison
