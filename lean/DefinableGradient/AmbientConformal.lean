module

public import DefinableGradient.EuclideanEnd
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The ambient change of chart and trace normalization

Theorem 1.3 (nri:unified), equations eq:main-chart and eq:main-normalized.
At a punctured point the chart and matrix action are prescribed. This
argument works on the entire original ball before its radius is reduced.
-/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace DefinableGradient

/-- Theorem 1.3 (nri:unified), eq:main-chart. Involutivity gives membership
in the image. The matrix is determined by its action on nonzero vectors. -/
theorem ambient_chart {n : ℕ+} {U : Set (Point n)} {p : Point n} {v ε : ℝ} (hv : IsSign v)
    {ι j : Point n → Point n} {Q : Point n → Mat n}
    (hi : ∀ x, x ≠ p → ι x = ‖x - p‖ ^ (v - 1) • (x - p))
    (hj : ∀ y w, y ≠ 0 → w ≠ 0 → j y = p + ‖y‖ ^ (v - 1) • y ∧
      Matrix.toEuclideanLin (Q y) w = w + ((v - 1) * ‖y‖ ^ (-2 : ℝ) * ⟪y, w⟫) • y)
    (y : Point n) (hy : y ∈ Metric.ball (0 : Point n) ε) (hne : y ≠ 0)
    (hu : p + ‖y‖ ^ (v - 1) • y ∈ U) :
    let P : Mat n := 1 + ((v - 1) * ‖y‖ ^ (v - 1)) • Matrix.vecMulVec y.ofLp y.ofLp
    y ∈ (ι '' (U \ {p})) ∩ Metric.ball 0 ε ∧ j y = p + ‖y‖ ^ (v - 1) • y ∧
      Q y = P ∧ P * P = 1 := by
  intro P
  have hP : P = euclideanQ v y := by
    rw [euclideanQ_off hne]
    unfold P
    rcases hv with rfl | rfl
    · rw [show (-1 : ℝ) - 1 = -2 by norm_num]
    · simp
  refine ⟨⟨?_, hy⟩, (hj y y hne hne).1, ?_, hP.symm ▸ euclideanQ_square hne hv⟩
  · obtain ⟨hφ, hinv⟩ := euclideanChart_inverse hne hv
    rw [zero_add, euclideanChart_off _ hφ, sub_zero] at hinv
    rw [euclideanChart_off _ hne, sub_zero] at hφ hinv
    have hxp : p + ‖y‖ ^ (v - 1) • y ≠ p := by
      simpa using hφ
    refine ⟨_, ⟨hu, hxp⟩, ?_⟩
    rw [hi _ hxp, add_sub_cancel_left]
    exact hinv
  · rw [hP]
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · exact (hj y w hne hw).2.trans (euclideanQ_apply hne v w).symm

/-- Theorem 1.3 (nri:unified), eq:main-normalized. By cyclicity of
trace and involutivity, only the positive scalar contributes to the
change of trace. It cancels in the normalized matrix. -/
theorem ambient_normalized {n : ℕ+} {P M N : Mat n} {a : ℝ}
    (hsq : P * P = 1) (ha : 0 < a) (he : N = a • (P * M * P)) :
    Matrix.trace N = a * Matrix.trace M ∧
    (Matrix.trace N)⁻¹ • N = P * ((Matrix.trace M)⁻¹ • M) * P := by
  have ht : Matrix.trace N = a * Matrix.trace M := by
    rw [he, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, hsq, one_mul]
  refine ⟨ht, ?_⟩
  rw [ht, he, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Theorem 1.3 (nri:unified). The ambient metric
satisfies the normalized chart compatibility required in Proposition 7.3. -/
theorem ambient_conformal {n : ℕ+} {U : Set (Point n)} {p : Point n} {v ε : ℝ} (hv : IsSign v)
    {ι j : Point n → Point n} {Q M N : Point n → Mat n} {a : Point n → ℝ}
    (hi : ∀ x, x ≠ p → ι x = ‖x - p‖ ^ (v - 1) • (x - p))
    (hj : ∀ y w, y ≠ 0 → w ≠ 0 → j y = p + ‖y‖ ^ (v - 1) • y ∧
      Matrix.toEuclideanLin (Q y) w = w + ((v - 1) * ‖y‖ ^ (-2 : ℝ) * ⟪y, w⟫) • y)
    (ha : ∀ y ∈ (ι '' (U \ {p})) ∩ Metric.ball 0 ε, 0 < a y)
    (he : ∀ y ∈ (ι '' (U \ {p})) ∩ Metric.ball 0 ε,
      N y = a y • (Q y * M (j y) * Q y))
    (y : Point n) (hy : y ∈ Metric.ball (0 : Point n) ε) (hne : y ≠ 0)
    (hu : p + ‖y‖ ^ (v - 1) • y ∈ U) :
    let P : Mat n := 1 + ((v - 1) * ‖y‖ ^ (v - 1)) • Matrix.vecMulVec y.ofLp y.ofLp
    (Matrix.trace (N y))⁻¹ • N y = P * ((Matrix.trace (M (p + ‖y‖ ^ (v - 1) • y)))⁻¹ •
      M (p + ‖y‖ ^ (v - 1) • y)) * P := by
  obtain ⟨hΩ, hjy, hQ, hsq⟩ := ambient_chart hv hi hj y hy hne hu
  have hmetric := he y hΩ
  rw [hjy, hQ] at hmetric
  exact (ambient_normalized hsq (ha y hΩ) hmetric).2

#print axioms ambient_chart
#print axioms ambient_normalized
#print axioms ambient_conformal

end DefinableGradient
