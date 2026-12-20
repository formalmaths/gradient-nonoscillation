module

public import DefinableGradient.FrameFactors
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Euclidean operator norms of the matrix decoding maps -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart.FrameSmooth

/-- Lemma 2.46 (eq:chart:partial). Every entry of a rectangular matrix is
bounded by its Euclidean operator norm. -/
theorem entry_norm {a d : ℕ} (A : Matrix (Fin a) (Fin d) ℝ) (i : Fin (a * d)) :
    |flatten A i| ≤ ‖A‖ := by
  rw [← Real.norm_eq_abs]
  exact Matrix.norm_apply_le_l2_opNorm A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Lemma 2.46 (eq:chart:finalbound). Reading a tuple as a matrix merely
reindexes the sum of squared entries giving the Frobenius norm. -/
theorem read_frobenius {a d : ℕ} (v : Point (a * d)) :
    (open scoped Matrix.Norms.Frobenius in ‖readMatrix a d v‖) = ‖v‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, EuclideanSpace.norm_eq]
  simp_rw [Real.rpow_two]
  congr 1
  have he := (finProdFinEquiv (m := a) (n := d)).sum_comp (fun i ↦ ‖v i‖ ^ 2)
  rw [Fintype.sum_prod_type] at he
  exact he

/-- Lemma 2.46 (nri:s2:frame), eq:chart:finalbound. The Euclidean
operator norm is at most the Frobenius norm, with no dimensional loss. -/
theorem read_norm (a d : ℕ) : ‖readMatrix a d‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact (Matrix.l2_opNorm_le_frobenius_norm _).trans_eq (read_frobenius v)

/-- Lemma 2.46 (nri:s2:frame), eq:chart:finalbound. Decoding the derivative
matrix directly as a linear operator has the same estimate. -/
theorem action_read_norm (a d : ℕ) : ‖chartAction.comp (readMatrix a d)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have h := ((readMatrix a d).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (read_norm a d) (norm_nonneg v))
  rw [Matrix.l2_opNorm_def (readMatrix a d v)] at h
  exact h

#print axioms entry_norm
#print axioms read_frobenius
#print axioms read_norm
#print axioms action_read_norm

end DefinableGradient.NormalChart.FrameSmooth
