module

public import DefinableGradient.DiskMetricUniform

/-! # Estimating the two auxiliary rows in operator norm -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-normalized), add the
three directional estimates in the base row. -/
theorem symmetric_sum {m : ℕ} (S R : Mat m) (c : Point m) {B χ H : ℝ}
    (hs : ‖toEuclideanLin S c‖ ≤ B * H) (hr : ‖R‖ ≤ B * χ) :
    ‖toEuclideanLin ((2 : ℝ) • S + R + Rᵀ) c‖ ≤ 2 * B * (χ * ‖c‖ + H) := by
  rw [map_add,LinearMap.add_apply,map_add toEuclideanLin,LinearMap.add_apply,
    map_smul toEuclideanLin,LinearMap.smul_apply]
  have ht := (transpose_bound R c).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  have h : ‖(2 : ℝ) • toEuclideanLin S c‖ ≤ 2 * (B * H) := by
    rw [norm_smul,Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left hs zero_le_two
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h (Freezing.action hr c))) ht).trans_eq (by ring))

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-normalized), bound the
Euclidean norm of the two rows by the sum of their norms. -/
theorem cat_bound {m k : ℕ} (s : Point m) (t : Point k) :
    ‖concatenate s t‖ ≤ ‖s‖ + ‖t‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),Fourth.norm_cat,add_sq]
  linarith only [show 0 ≤ 2 * ‖s‖ * ‖t‖ by positivity]

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-normalized), a pointwise
bound for the auxiliary matrix using the five uniform estimates. -/
theorem row_estimate (hy : y ∈ C.W) (hz : z ∈ C.D) (c : Point C.m) (Z : Point C.k)
    {B : ℝ} (hm : ‖C.M (C.P y)‖ ≤ B)
    (hY : C.a y * ‖fderiv ℝ (fun x ↦ w C (x, z)) y‖ ≤ 1)
    (hZ : ‖fderiv ℝ (fun r ↦ w C (y, r)) z‖ ≤ 1)
    (hR : ‖R C y z‖ ≤ B * ‖y‖ ^ ((C.β : ℝ) - 1))
    (hS : ‖toEuclideanLin (S C y z) c‖ ≤ B *
      (‖fderiv ℝ (fderiv ℝ C.P) y c‖ + ‖fderiv ℝ (gradient C.a) y c‖)) :
    let D := auxiliary C y z
    ‖toEuclideanLin (scale C y * (Dᵀ * A C y * D - baseline C y)) (concatenate c Z)‖ ≤
      2 * B * (‖y‖ ^ ((C.β : ℝ) - 1) * ‖c‖ + ‖fderiv ℝ (fderiv ℝ C.P) y c‖ +
        ‖fderiv ℝ (gradient C.a) y c‖ + ‖fderiv ℝ (w C) (y, z) (c, Z)‖) := by
  let Dw := fderiv ℝ (w C) (y,z) (c,Z)
  let d := toEuclideanLin (C.M (C.P y)) Dw
  have hd : ‖d‖ ≤ B * ‖Dw‖ := Freezing.action hm Dw
  have ha := C.width.2.1 y (C.baseW.1.1 hy)
  have h₁ : ‖C.a y • toEuclideanLin (jacobian (fun x ↦ w C (x,z)) y)ᵀ d‖ ≤ B * ‖Dw‖ := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left (transpose_bound _ _) ha.le).trans ?_
    rw [← mul_assoc,FrameSmooth.jac_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hY).trans hd
  have h₂ : ‖toEuclideanLin (jacobian (fun r ↦ w C (y,r)) z)ᵀ d‖ ≤ B * ‖Dw‖ := by
    refine (transpose_bound _ _).trans ?_
    rw [FrameSmooth.jac_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hZ).trans hd
  dsimp only
  rw [auxiliary_rows C hy hz c Z]
  exact (cat_bound _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (symmetric_sum _ _ c hS hR) h₁)) h₂).trans_eq (by unfold Dw; ring))

#print axioms symmetric_sum
#print axioms cat_bound
#print axioms row_estimate

end DefinableGradient.NormalChart.DiskMetric
