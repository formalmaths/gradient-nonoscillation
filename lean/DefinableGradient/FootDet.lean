module

public import DefinableGradient.FootFactors

/-! # The nonzero Jacobian of the coordinate change -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jacobian). The Neumann
series applies to the base block. The other diagonal block has positive
determinant since the width is positive. -/
theorem theta_det
    {W : Set (Point C.m)} (hw : W ⊆ C.U) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C))
    {Y} (hs : Y ⊆ W)
    (hf : ∀ y ∈ Y, ∀ z ∈ enlarged C,
      ‖phi C ψ (y, z) - y‖ < C.a y / 16 ∧
      ‖fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y - ContinuousLinearMap.id ℝ _‖ < 1 / 2 ∧
      |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| < 1 / 4)
    {y} (hy : y ∈ Y) {z} (hz : z ∈ C.D) :
    LinearMap.det (fderiv ℝ (theta C ψ) (y, z)).toLinearMap ≠ 0 := by
  have hu := hw (hs hy)
  have ha := C.width.2.1 _ hu
  have hz' := disk_subset C hz
  have hv : ‖C.a y • z‖ < (C.K + 2) * C.a y := by
    rw [enlarged,Metric.mem_ball,dist_zero_right] at hz'
    rw [norm_smul,Real.norm_of_nonneg ha.le,mul_comm]
    exact mul_lt_mul_of_pos_right hz' ha
  have hn : tube C W ∈ 𝓝 (y,C.a y • z) := by
    have h₁ := continuousAt_fst (p := (y,C.a y • z)) (ho.mem_nhds (hs hy))
    have h₂ : ContinuousAt (fun x : Point C.m × Point C.k ↦ (C.K + 2) * C.a x.1)
        (y,C.a y • z) :=
      continuousAt_const.mul
        ((C.width.1.continuousOn.continuousAt (C.base.1.mem_nhds hu)).comp continuousAt_fst)
    have h₃ := (continuousAt_snd (p := (y,C.a y • z))).norm.eventually_lt h₂ hv
    filter_upwards [h₁,h₃] with x hx hx' using ⟨hx,hx'⟩
  have hl := ((ell_regular C ψ hw hc).contDiffAt hn).differentiableAt (by norm_num)
  rw [factors C ψ hu hl]
  refine mul_ne_zero (pow_ne_zero _ ha.ne') (chart_det_of_unit ?_)
  let D := fderiv ℝ (fun x ↦ ell C ψ (x,C.a y • z)) y
  have h : ‖1 - D‖ < 1 := by
    rw [norm_sub_rev]
    exact (hf y hy z hz').2.1.trans (by norm_num)
  have hD := IsUnit.one_sub_of_norm_lt_one h
  rwa [sub_sub_cancel] at hD

#print axioms theta_det

end DefinableGradient.NormalChart.Foot
