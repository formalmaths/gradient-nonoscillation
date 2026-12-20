module

public import DefinableGradient.DiskMetricScale

/-! # Bounds on both components of the lifted direction -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:pull), bound the two
components of Dθ by the specified weighted sum of the input lengths. -/
theorem components (hy : y ∈ C.W) (hz : z ∈ C.D)
    (hg : ‖gradient C.a y‖ ≤ 1)
    (hf : (C.a y)⁻¹ * (‖C.b (y, z) - y‖ + ‖fderiv ℝ (fun v ↦ C.b (y, v)) z‖) +
      ‖fderiv ℝ (fun u ↦ C.b (u, z)) y - 1‖ ≤ 1) (c : Point C.m) (Z : Point C.k) :
      ‖tangent C (y, z) c Z‖ + ‖normal C (y, z) c Z‖ ≤
        (C.K + 3) * (‖c‖ + C.a y * ‖Z‖) := by
  have hp := C.width.2.1 y (C.baseW.1.1 hy)
  have hn := (ProfileJet.lift_regular C).1.mem_nhds (show (y,z) ∈ C.W ×ˢ C.D from ⟨hy,hz⟩)
  have hb := (C.foot.1.contDiffAt hn).differentiableAt (by norm_num)
  let Y := fderiv ℝ (fun u ↦ C.b (u,z)) y
  let V := fderiv ℝ (fun v ↦ C.b (y,v)) z
  have hY : ‖Y - 1‖ ≤ 1 := (le_add_of_nonneg_left (by positivity)).trans hf
  have hV : ‖V‖ ≤ C.a y := by
    have hv := (le_add_of_nonneg_right (norm_nonneg _)).trans hf
    rw [inv_mul_le_iff₀ hp,mul_one] at hv
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hv
  have h₁ : ‖Y c‖ ≤ 2 * ‖c‖ := by
    have he : ‖Y c - c‖ ≤ ‖c‖ :=
      ((Y-1).le_opNorm c).trans (mul_le_of_le_one_left (norm_nonneg _) hY)
    rw [two_mul]
    exact (le_trans (le_of_eq (congrArg norm (sub_add_cancel (Y c) c).symm))
      ((norm_add_le _ _).trans (add_le_add he le_rfl)))
  have ht : ‖tangent C (y,z) c Z‖ ≤ 2 * ‖c‖ + C.a y * ‖Z‖ := by
    rw [tangent,direction hb]
    exact (norm_add_le _ _).trans (add_le_add h₁
      ((V.le_opNorm Z).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))))
  have hr : ‖normal C (y,z) c Z‖ ≤ C.a y * ‖Z‖ + ‖c‖ * (C.K+1) := by
    rw [gradient,LinearIsometryEquiv.norm_map] at hg
    have h := ((fderiv ℝ C.a y).le_opNorm c).trans (mul_le_of_le_one_left (norm_nonneg _) hg)
    rw [C.disk,Metric.mem_ball,dist_zero_right] at hz
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hp.le]
    exact add_le_add le_rfl (mul_le_mul h hz.le (norm_nonneg _) (norm_nonneg _))
  refine (add_le_add ht hr).trans ?_
  have hK := C.hK
  linarith only [show 0 ≤ (C.K + 1) * (C.a y * ‖Z‖) from
    mul_nonneg (by linarith) (by positivity)]

#print axioms components

end DefinableGradient.NormalChart.DiskMetric
