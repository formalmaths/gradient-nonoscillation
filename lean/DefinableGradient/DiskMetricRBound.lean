module

public import DefinableGradient.DiskMetricSR

/-! # The varying metric term and the energy factor -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-normalized), bound 𝔕 in
operator norm so that the same estimate applies to its transpose. -/
theorem R_bound {K χ : ℝ} (hk : 1 ≤ K) (hχ : 0 ≤ χ)
    (hp : ‖fderiv ℝ C.P y‖ ≤ K) (hg : ‖gradient C.a y‖ ≤ 1)
    (hw : ‖w C (y, z)‖ ≤ 1) (hm : ‖fderiv ℝ C.𝓜 y‖ ≤ K * χ) :
    ‖R C y z‖ ≤ (K + 1) * K * χ := by
  have hk' : 0 < K := lt_of_lt_of_le zero_lt_one hk
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro c
  let p := w C (y,z)
  let T := fderiv ℝ C.𝓜 y c
  let q := chartAction T p
  have ht : ‖T‖ ≤ K * χ * ‖c‖ :=
    ((fderiv ℝ C.𝓜 y).le_opNorm c).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  have hq : ‖q‖ ≤ K * χ * ‖c‖ :=
    (Freezing.action ht p).trans (mul_le_of_le_one_right (by positivity) hw)
  have hi : |⟪p,q⟫| ≤ ‖q‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hw)
  change ‖toEuclideanLin (R C y z) c‖ ≤ _
  rw [R_apply]
  refine (norm_sub_le _ _).trans (le_trans (b := K * ‖q‖ + ‖q‖) (add_le_add ?_ ?_) ?_)
  · rw [norm_neg]
    refine (transpose_bound _ _).trans ?_
    rw [FrameSmooth.jac_norm]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
    exact (mul_le_of_le_one_right (by positivity) hg).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans hi)
  · rw [← add_one_mul,mul_assoc (K + 1) K,mul_assoc]
    exact mul_le_mul_of_nonneg_left hq (by positivity)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:aux-normalized), boundedness
of γ by the jet equation on the bounded disk. -/
theorem gamma_bound (hy : y ∈ C.W) (hz : z ∈ C.D) {H : ℝ}
    (hw : ‖w C (y, z)‖ ≤ 1) (hm : ‖C.M (C.P y)‖ ≤ H) :
    |gamma C (y,z)| ≤ 1 + (C.K + 1)^2 + H := by
  have hh := (norm_nonneg _).trans hm
  have hu : ‖z‖ ≤ C.K + 1 := by
    rw [C.disk,Metric.mem_ball,dist_zero_right] at hz
    exact hz.le
  have hp := (Freezing.action hm (w C (y,z))).trans (mul_le_of_le_one_right hh hw)
  rw [(branch C hy hz).2,abs_mul,abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
    ((abs_sub _ _).trans (add_le_add ?_ ?_))
  · refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_of_nonneg (sq_nonneg _)]
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hu _)
  · exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans hp)

#print axioms R_bound
#print axioms gamma_bound

end DefinableGradient.NormalChart.DiskMetric
