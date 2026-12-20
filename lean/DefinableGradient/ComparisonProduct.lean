module

public import DefinableGradient.ComparisonCorrection
public import DefinableGradient.SphereFieldDiagonal

/-! # The product connection in the dual covariant derivative -/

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

/-- Lemma 4.12 (nri:rows). The product metric in the definition of the
dual covariant derivative. -/
def productMetric (y : Point (C.m + 1)) := diskDiag (C.g (base y)) (1 : Mat 1)

/-- Lemma 4.12 (nri:rows). Differentiating the product metric leaves
just the base block of the derivative, with a zero in the last slot. -/
theorem product_deriv (hb : base y ∈ C.U) (z u v : Point (C.m + 1)) :
    ⟪u,toEuclideanLin (fderiv ℝ (productMetric C) y z) v⟫ =
      ⟪base u,toEuclideanLin (fderiv ℝ C.g (base y) (base z)) (base v)⟫ := by
  let A := (Polar.Comparison.pad C.m).toContinuousLinearMap
  have hd := ((A.hasFDerivAt.comp y ((regular_metric C hb).hasFDerivAt.comp y
    (show HasFDerivAt base foot y from foot.hasFDerivAt))).add_const
      (diskDiag (0 : Mat C.m) (1 : Mat 1))).congr_of_eventuallyEq
        (f₁ := productMetric C) (by
          filter_upwards with x
          change diskDiag (C.g (base x)) (1 : Mat 1) =
            diskDiag (C.g (base x)) (0 : Mat 1) + diskDiag (0 : Mat C.m) (1 : Mat 1)
          ext i j
          cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [diskDiag])
  have h : fderiv ℝ (productMetric C) y z =
      diskDiag (fderiv ℝ C.g (base y) (base z)) (0 : Mat 1) :=
    DFunLike.congr_fun hd.fderiv z
  have he (x : Point (C.m + 1)) : pair (base x) (Lift.last x) = x :=
    (splitHomeo C.m).apply_symm_apply _
  rw [h]
  conv_lhs => rw [← he u,← he v,pair,pair,DiskMetric.diagonal,Barrier.inner_concat]
  simp

/-- Lemma 4.12 (nri:rows, after eq:lift-correction). Test the Koszul formula
for constant fields v,z against every ξ in the product. The unique correction
is (Γ,0), as in the definition of Lift.dual. -/
theorem product_koszul (hb : base y ∈ C.U) (z v u : Point (C.m + 1)) :
    (∀ ξ, 2 * ⟪ξ,toEuclideanLin (productMetric C y) u⟫ =
      ⟪ξ,toEuclideanLin (fderiv ℝ (productMetric C) y z) v⟫ +
      ⟪ξ,toEuclideanLin (fderiv ℝ (productMetric C) y v) z⟫ -
      ⟪z,toEuclideanLin (fderiv ℝ (productMetric C) y ξ) v⟫) ↔
      u = pair (correction C.g (base y) (base z) (base v)) 0 := by
  let Γ := correction C.g (base y) (base z) (base v)
  have hp (ξ : Point (C.m + 1)) : ⟪ξ,toEuclideanLin (productMetric C y) (pair Γ 0)⟫ =
      ⟪base ξ,toEuclideanLin (C.g (base y)) Γ⟫ := by
    have he : pair (base ξ) (Lift.last ξ) = ξ := (splitHomeo C.m).apply_symm_apply _
    conv_lhs => rw [← he,productMetric,pair,pair,DiskMetric.diagonal,Rotation.act_one,
      Barrier.inner_concat]
    have hz : singletonCoord 0 = (0 : Point 1) := rfl
    rw [hz,inner_zero_right,add_zero]
  simp only [product_deriv C hb,← christoffel C hb]
  constructor
  · intro h
    have he : toEuclideanLin (productMetric C y) u =
        toEuclideanLin (productMetric C y) (pair Γ 0) := by
      apply ext_inner_left ℝ
      intro ξ
      rw [hp]
      exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (h ξ)
    have hd : (productMetric C y).PosDef :=
      (Polar.Comparison.diagonal_pos (Bands.graph_metric_pos C.toNormal hb)).1
    have hinv := isUnit_iff_ne_zero.mpr hd.det_pos.ne'
    have hu := congrArg (toEuclideanLin (productMetric C y)⁻¹) he
    rwa [← Rotation.act_mul,← Rotation.act_mul,nonsing_inv_mul _ hinv,
      Rotation.act_one,Rotation.act_one] at hu
  · rintro rfl ξ
    exact congrArg (fun r : ℝ ↦ 2 * r) (hp ξ)

#print axioms productMetric
#print axioms product_deriv
#print axioms product_koszul

end DefinableGradient.Lift.Comparison
