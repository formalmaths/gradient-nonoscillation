module

public import DefinableGradient.ExceptionalProfileFlat

/-! # The normalized profile error -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

variable (C : Width) {O : Set (Point C.m)} {K H : ℝ} {A : Mat C.k}
  {R : Matrix (Fin C.k) (Fin C.m) ℝ}
  {τ a c : ℝ}

set_option maxHeartbeats 500000 in
-- Expand all three contributions to the error before dividing by c.
/-- Lemma 3.35(ii) (nri:r3:good, eq:s3-remainder through eq:s3-vertical).
Here a and c are the widths at B and b. -/
theorem estimate (ha : 0 < a)
    (ht : 0 < τ) (ht' : τ < 1 / 2) (hc : |c - a| < τ * a)
    {F : Mat C.k} {u v : Point C.k} (hu : ‖u‖ ≤ K) (hf : ‖F - A‖ < τ)
    (hr : ‖a • toEuclideanLin F u - c • v‖ ≤ 2 * τ * H * a) :
    c ≤ 2 * a ∧ ‖v - toEuclideanLin A u‖ ≤ 2 * τ * (2 * H + K + K * ‖A‖) := by
  obtain ⟨hl,hg⟩ := abs_lt.mp hc
  have hsmall := mul_lt_mul_of_pos_right ht' ha
  have hlo : a / 2 ≤ c := by linarith
  refine ⟨by linarith,?_⟩
  have h₁ : ‖a • toEuclideanLin (F - A) u‖ ≤ a * (τ * K) := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left ((l2_opNorm_mulVec _ u.ofLp).trans
      (mul_le_mul hf.le hu (norm_nonneg _) ht.le)) ha.le
  have h₂ : ‖(a - c) • toEuclideanLin A u‖ ≤ τ * a * (‖A‖ * K) := by
    rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul hc.le ((l2_opNorm_mulVec A u.ofLp).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) (norm_nonneg _) (by positivity)
  have h₃ : c • (v - toEuclideanLin A u) =
      (c • v - a • toEuclideanLin F u) + a • toEuclideanLin (F - A) u +
      (a - c) • toEuclideanLin A u := by
    rw [map_sub,LinearMap.sub_apply,sub_smul,smul_sub,smul_sub]
    abel
  rw [norm_sub_rev] at hr
  apply le_of_mul_le_mul_left _ (half_pos ha)
  calc
    _ ≤ c * ‖v - toEuclideanLin A u‖ := mul_le_mul_of_nonneg_right hlo (norm_nonneg _)
    _ = ‖c • (v - toEuclideanLin A u)‖ :=
      (norm_smul_of_nonneg ((half_pos ha).le.trans hlo) _).symm
    _ ≤ 2 * τ * H * a + a * (τ * K) + τ * a * (‖A‖ * K) := by
      rw [h₃]
      exact (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hr h₁)) h₂)
    _ = _ := by ring

#print axioms estimate

end DefinableGradient.NormalChart.ExceptionalProfile
