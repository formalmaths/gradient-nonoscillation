module

public import DefinableGradient.LiftPayProducts

/-! # Controlling the normalized displacement -/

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
    {π : Fin (C.m + 1) → Fin C.q} {υ : Fin (C.m + 1) → Point C.m → Point (C.m + 1)}
    {w : Point C.m → Point (C.m + 1)}
open Bands
open Rows

/-- Lemma 4.11 (nri:pk:lift, eq:lift-controlled). The weight absorbs s‖Df‖
up to u and the full fourth-order displacement denominator. -/
theorem weight_absorbs (hy : y ∈ C.annulus) (i : Fin C.q) (z : Point (C.m + 1)) :
    weight C (base y) i z * Lift.last y * ‖dObs C.f i z‖ ≤
      C.u y / (1 + ‖displacement C (base y) z‖^2)^2 := by
  have hu := (annular C hy).2.1
  have ha := C.width.2.1 _ hu.1
  have hs : 0 < Lift.last y := hu.2
  rw [weight,C.ratio _ hu]
  field_simp
  nlinarith

/-- Lemma 4.11 (nri:pk:lift, eq:lift-controlled). Scalar estimate for the
second term, using the annular lower bound. -/
theorem ratio_cost {u t r : ℝ} (hu : 3 / 5 ≤ u) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    u⁻¹ * t * r / (1 + t^2)^2 ≤ 2 * r := by
  have hp : 0 < u := by linarith
  have h : t ≤ (1 + t^2)^2 := by nlinarith [sq_nonneg (1-t),sq_nonneg (t^2)]
  have hi : u⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2 * (1 + t^2)^2 * r := by gcongr
    _ = _ := by ring

/-- Lemma 4.11 (nri:pk:lift, eq:lift-controlled). First differentiate τ=uθ,
then apply compression and the height bound. -/
theorem controlled (hy : y ∈ C.annulus) (hw : DifferentiableAt ℝ w (base y))
    (ht : DifferentiableAt ℝ (tau C w) (base y))
    (hz : ContDiff ℝ 1 (compactify : Point (C.m + 1) → Point (C.m + 1)))
    (v : Point (C.m + 1)) (i : Fin C.q) :
    let b := base y
    let t := tau C w b
    let R := (‖fderiv ℝ (tau C w) b (base v)‖ + (C.u y)⁻¹ * ‖t‖ *
      |fderiv ℝ C.u y v|) / (1 + ‖t‖^2)^2
    weight C b i (w b) * Lift.last y * ‖dObs C.f i (w b)‖ *
        ‖fderiv ℝ (theta C w) y v‖ ≤ R ∧
    R ≤ ‖fderiv ℝ (compactify ∘ tau C w) b (base v)‖ + 2 * |fderiv ℝ C.u y v| := by
  intro b t R
  have ha := annular C hy
  have hp := (products C w ha.2.1).1
  constructor
  · refine (mul_le_mul_of_nonneg_right (weight_absorbs C hy i (w b)) (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Real.norm_of_nonneg hp.le,← norm_smul,
      eq_sub_of_add_eq (product_derivatives C ha.1 hw ht v).1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,theta,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,Real.norm_eq_abs,
      mul_comm |fderiv ℝ C.u y v|,Real.norm_of_nonneg hp.le]
  · unfold R
    rw [add_div, fderiv_comp b (hz.differentiable one_ne_zero _) ht,
      ContinuousLinearMap.comp_apply]
    exact add_le_add (compressed _ _) (ratio_cost ha.2.2.1.1 (norm_nonneg _) (abs_nonneg _))

#print axioms weight_absorbs
#print axioms ratio_cost
#print axioms controlled

end DefinableGradient.Lift.Sample
