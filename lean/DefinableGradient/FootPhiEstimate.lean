module

public import DefinableGradient.FootImplicitBound

/-! # The derivatives of the base coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)


/-- Lemma 3.13 (nri:glorder:dual, eq:disk:varphi). Apply the implicit
derivative estimate to both coordinate slices and use φ = y + aψ. -/
theorem phi_estimate
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    {W : Set (Point C.m)} (hW : IsOpen W)
    {ψ : Point C.m × Point C.k → Point C.m}
    (hc : ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C))
    (he : ∀ x ∈ W ×ˢ enlarged C, residual C ι (x, ψ x) = 0)
    {y} (hy : y ∈ W) (hy' : y ∈ base C) {z} (hz : z ∈ enlarged C)
    (hu : ψ (y, z) ∈ closedUnit C)
    {H : ℝ} (hH : 1 ≤ H)
    (hd : (jacobian (fun s ↦ residual C ι ((y, z), s)) (ψ (y, z))).det ≠ 0)
    (hb : ‖(jacobian (fun s ↦ residual C ι ((y, z), s)) (ψ (y, z)))⁻¹‖ ≤ 2 * H)
    {t : ℝ} (ha : ‖fderiv ℝ C.a y‖ ≤ t)
    (hf : C.a y * ‖fderiv ℝ (fun x ↦ residual C ι ((x, z), ψ (y, z))) y‖ ≤ t) :
    ‖fderiv ℝ (fun x ↦ phi C ψ (x, z)) y - ContinuousLinearMap.id ℝ _‖ +
      (C.a y)⁻¹ * ‖fderiv ℝ (fun r ↦ phi C ψ (y, r)) z‖ ≤
        (2 * H + 1 + 2 * H * (C.K + 2)) * t := by
  let q := ψ (y,z)
  have hh := zero_lt_one.trans_le hH
  have h₀ := C.width.2.1 _ hy'.1
  have hs : q ∈ displacements C := Metric.closedBall_subset_ball one_lt_two hu
  have hv := (((regular C ι hi).1.contDiffAt ((open_box C).mem_nhds
    (show ((y,z),q) ∈ box C from ⟨⟨hy',hz⟩,hs⟩))).differentiableAt (by norm_num))
  have hp := (hc.contDiffAt ((hW.prod Metric.isOpen_ball).mem_nhds
    (show (y,z) ∈ W ×ˢ enlarged C from ⟨hy,hz⟩))).differentiableAt (by norm_num)
  have h₁ : DifferentiableAt ℝ (fun x ↦ (x,z)) y :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have h₂ : DifferentiableAt ℝ (fun r ↦ (y,r)) z :=
    (differentiableAt_const y).prodMk differentiableAt_id
  have hp₁ := hp.comp y h₁
  have hp₂ := hp.comp z h₂
  have hb₁ := implicit_bound h₁ hp₁ hv
    (by filter_upwards [hW.mem_nhds hy] with x hx using he (x,z) ⟨hx,hz⟩) hd hb
  have hb₂ := implicit_bound h₂ hp₂ hv
    (by filter_upwards [Metric.isOpen_ball.mem_nhds hz] with r hr using he (y,r) ⟨hy,hr⟩) hd hb
  have hq : ‖q‖ ≤ 1 := by simpa only [closedUnit,Metric.mem_closedBall,dist_zero_right] using hu
  have ha' := (C.width.1.contDiffAt (C.base.1.mem_nhds hy'.1)).differentiableAt (by norm_num)
  have hY : ‖fderiv ℝ (fun x ↦ phi C ψ (x,z)) y - ContinuousLinearMap.id ℝ _‖ ≤
      2 * H * t + t := by
    have h := (hasFDerivAt_id y).add (ha'.hasFDerivAt.smul hp₁.hasFDerivAt)
    change ‖fderiv ℝ (id + C.a • (ψ ∘ fun x ↦ (x,z))) y - ContinuousLinearMap.id ℝ _‖ ≤ _
    rw [h.fderiv,add_sub_cancel_left]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg h₀.le]
      refine (mul_le_mul_of_nonneg_left hb₁ h₀.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hf (by positivity)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_of_le_one_right (norm_nonneg _) hq).trans ha
  have hZ : (C.a y)⁻¹ * ‖fderiv ℝ (fun r ↦ phi C ψ (y,r)) z‖ ≤
      2 * H * (t * (C.K + 2)) := by
    have h := (hp₂.hasFDerivAt.const_smul (C.a y)).const_add y
    change (C.a y)⁻¹ * ‖fderiv ℝ (fun r ↦ y + (C.a y • (ψ ∘ Prod.mk y)) r) z‖ ≤ _
    rw [h.fderiv,norm_smul,Real.norm_of_nonneg h₀.le,inv_mul_cancel_left₀ h₀.ne']
    refine hb₂.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    change ‖fderiv ℝ (fun r ↦ residual C ι ((y,r),q)) z‖ ≤ _
    rw [(partial_disk C ι hi hy' hz hu).fderiv]
    have hz' : ‖z‖ < C.K + 2 := by simpa only [enlarged,Metric.mem_ball,dist_zero_right] using hz
    have hg : ‖gradient C.a y‖ ≤ t := by rwa [gradient,LinearIsometryEquiv.norm_map]
    have hM := tensor_bound (gradient C.a y) z
    rw [l2_opNorm_def] at hM
    exact hM.trans (mul_le_mul hg hz'.le (norm_nonneg _) ((norm_nonneg _).trans ha))
  exact (add_le_add hY hZ).trans_eq (by ring)

#print axioms phi_estimate

end DefinableGradient.NormalChart.Foot
