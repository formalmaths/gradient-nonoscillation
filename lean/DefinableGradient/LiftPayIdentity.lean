module

public import DefinableGradient.LiftPayControlled

/-! # The exact payment identity and the bound for a selected row -/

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

/-- Lemma 4.11 (nri:pk:lift, eq:lift-pay-identity). Differentiate the
sampled observation and substitute the derivative of sθ. -/
theorem pay_identity (hy : y ∈ C.annulus) (hw : DifferentiableAt ℝ w (base y))
    (hm : w (base y) ∈ C.O) (ht : DifferentiableAt ℝ (tau C w) (base y))
    (v : Point (C.m + 1)) (i : Fin C.q) :
    functional C i (w (base y)) (toEuclideanLin (C.proj y) v) =
      Lift.last y * fderiv ℝ (phi C i w) (base y) (base v) -
      (Lift.last y)^2 * dObs C.f i (w (base y)) (fderiv ℝ (theta C w) y v) := by
  have ha := annular C hy
  have hf := ((contDiffOn_euclidean.mp C.obs.1 i).contDiffAt
    (C.obsDomain.2.2.1.mem_nhds hm)).differentiableAt one_ne_zero
  have hφ : fderiv ℝ (phi C i w) (base y) =
      (dObs C.f i (w (base y))).comp (fderiv ℝ w (base y)) :=
    (hf.hasFDerivAt.comp (base y) hw.hasFDerivAt).fderiv
  have hd := eq_sub_iff_add_eq.mp (product_derivatives C ha.1 hw ht v).2
  rw [sample C ha.2.1,hφ,ContinuousLinearMap.comp_apply,← hd,
    ← (products C w ha.2.1).2.2]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

/-- Lemma 4.11 (nri:pk:lift, eq:lift-paid). Bound one weighted row before
taking the Euclidean norm of all p rows. -/
theorem pay_row (hy : y ∈ C.annulus) (hw : DifferentiableAt ℝ w (base y))
    (hm : w (base y) ∈ C.O) (ht : DifferentiableAt ℝ (tau C w) (base y))
    (hz : ContDiff ℝ 1 (compactify : Point (C.m + 1) → Point (C.m + 1)))
    (v : Point (C.m + 1)) (i : Fin C.q) {M : ℝ}
    (hφ : |fderiv ℝ (phi C i w) (base y) (base v)| ≤ M)
    (hζ : ‖fderiv ℝ (compactify ∘ tau C w) (base y) (base v)‖ ≤ M) :
    |⟪weighted C (base y) i (w (base y)),toEuclideanLin (C.proj y) v⟫| ≤
      2 * Lift.last y * (M + |fderiv ℝ C.u y v|) := by
  have hu := (annular C hy).2.1
  have hs : 0 < Lift.last y := hu.2
  have he := (weight_bounds C hu.1 i (w (base y))).1
  have hc := controlled C hy hw ht hz v i
  have hc' := (hc.1.trans hc.2).trans (add_le_add_left hζ _)
  rw [evaluation C hu.1,pay_identity C hy hw hm ht]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) he.1.le).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg (sq_nonneg (Lift.last y)),mul_add]
  have h₁ := (mul_le_of_le_one_left (mul_nonneg hs.le
    (abs_nonneg (fderiv ℝ (phi C i w) (base y) (base v)))) he.2).trans
    (mul_le_mul_of_nonneg_left hφ hs.le)
  have h₂ := (dObs C.f i (w (base y))).le_opNorm (fderiv ℝ (theta C w) y v)
  rw [Real.norm_eq_abs] at h₂
  refine add_le_add h₁ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)) he.1.le) |>.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hc' hs.le]

#print axioms pay_identity
#print axioms pay_row

end DefinableGradient.Lift.Sample
