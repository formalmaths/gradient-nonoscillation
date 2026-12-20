module

public import DefinableGradient.FrameSylvester
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.Matrix.Order

/-!
# Smoothness of the positive inverse square root in Lemma 2.46

The local inverse of the matrix square at the positive root gives a smooth
extension in the ambient matrix space. On the positive cone it agrees
locally with the positive square root by continuity of that root.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder
namespace DefinableGradient.NormalChart

/-- Lemma 2.46 (nri:s2:frame), matrix inversion is smooth at each unit. -/
theorem inverse_matrix_smooth (a : ℕ) :
    ContDiffOn ℝ ∞ (fun A : Mat a ↦ A⁻¹) {A | A.PosDef} := by
  intro A hA
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (show A.PosDef from hA).det_pos.ne')
  have h : ContDiffAt ℝ ∞ Ring.inverse A :=
    contDiffAt_ringInverse ℝ hu.unit
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact h.contDiffWithinAt

/-- Lemma 2.46 (nri:s2:frame), a positive definite matrix has a
positive definite square root. -/
theorem root_positive {a : ℕ} {A : Mat a} (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  apply (CFC.sqrt_nonneg A).posSemidef.posDef_iff_det_ne_zero.mpr
  have h := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg)
  rw [Matrix.det_mul] at h
  exact left_ne_zero_of_mul (h.trans_ne hA.det_pos.ne')

/-- Lemma 2.46 (nri:s2:frame), apply the inverse function theorem to
the matrix square, using the Sylvester isomorphism for its derivative.
Continuity of the positive root identifies the local branch. -/
theorem positive_sqrt_smooth (a : ℕ) :
    ContDiffOn ℝ ∞ (fun A : Mat a ↦ CFC.sqrt A) {A | A.PosDef} := by
  intro A hA
  change A.PosDef at hA
  let F := fun B : Mat a ↦ B * B
  let B := CFC.sqrt A
  have hb : B.PosDef := root_positive hA
  have hsq : F B = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hf : ContDiffAt ℝ ∞ F B := contDiffAt_id.mul contDiffAt_id
  let L := sylvesterEquiv B hb
  have hd : HasFDerivAt F (L : Mat a →L[ℝ] Mat a) B := square_hasFDerivAt B hb
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g := hf.localInverse hd hn
  have hg : ContDiffAt ℝ ∞ g A := hsq ▸ hf.to_localInverse hd hn
  have hgl : ∀ᶠ X in 𝓝 B, g (F X) = X := (hf.hasStrictFDerivAt hd hn).eventually_left_inverse
  have hcont : ContinuousWithinAt CFC.sqrt {X : Mat a | X.PosDef} A :=
    (CFC.continuousOn_sqrt A hA.posSemidef.nonneg).mono
      (fun X hx ↦ (show X.PosDef from hx).posSemidef.nonneg)
  apply hg.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hA
  filter_upwards [hcont.eventually hgl, self_mem_nhdsWithin] with X he hx
  have hx' : F (CFC.sqrt X) = X :=
    CFC.sqrt_mul_sqrt_self X (show X.PosDef from hx).posSemidef.nonneg
  exact he.symm.trans (congrArg g hx')

/-- Lemma 2.46 (nri:s2:frame), smoothness of K(A) = A^(-1/2) on
the positive definite cone. -/
theorem inverse_sqrt_smooth (a : ℕ) :
    ContDiffOn ℝ ∞ (fun A : Mat a ↦ CFC.sqrt A⁻¹) {A | A.PosDef} :=
  (positive_sqrt_smooth a).comp (inverse_matrix_smooth a) (fun A hA ↦
    (show A.PosDef from hA).inv)

#print axioms inverse_matrix_smooth
#print axioms root_positive
#print axioms positive_sqrt_smooth
#print axioms inverse_sqrt_smooth

end DefinableGradient.NormalChart
