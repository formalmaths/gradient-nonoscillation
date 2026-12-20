module

public import DefinableGradient.FootEllEstimate
public import DefinableGradient.FootScale

/-! # The three fixed-width estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)


/-- Lemma 3.13 (nri:glorder:dual, eq:disk:fixed). The three strict
bounds on a single open restriction, for the full enlarged disk. -/
theorem fixed_width
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    {W : Set (Point C.m)} (hv : W ∈ C.family) (ho : IsOpen W)
    {H : ℝ} (hb : ∀ y ∈ W,
      ‖fderiv ℝ C.P y‖ + ‖C.N y‖ + ‖C.M (C.P y)‖ + ‖(C.M (C.P y))⁻¹‖ +
      ‖(C.g y)⁻¹‖ + ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ H)
    (hH : 1 ≤ H) (hs : W ⊆ base C)
    {ψ : Point C.m × Point C.k → Point C.m}
    (hc : ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C))
    (hq : ∀ x ∈ W ×ˢ enlarged C,
      (∀ s ∈ closedUnit C, residual C ι (x, s) = 0 ↔ s = ψ x) ∧
      ‖ψ x‖ ≤ 2 * ‖chartAction (C.g x.1)⁻¹ (residual C ι (x, 0))‖ ∧
      2 * ‖chartAction (C.g x.1)⁻¹ (residual C ι (x, 0))‖ ≤ 1 / 2 ∧
      (jacobian (fun t ↦ residual C ι (x, t)) (ψ x)).det ≠ 0 ∧
      ‖(jacobian (fun t ↦ residual C ι (x, t)) (ψ x))⁻¹‖ ≤ 2 * H) :
    ∃ Y ∈ C.family, IsOpen Y ∧ Y ⊆ W ∧ ∀ y ∈ Y, ∀ z ∈ enlarged C,
      ‖phi C ψ (y, z) - y‖ < C.a y / 16 ∧
      ‖fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y - ContinuousLinearMap.id ℝ _‖ < 1 / 2 ∧
      |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| < 1 / 4 := by
  have hK := zero_lt_one.trans_le C.hK
  let L := 1 + (C.K + 2)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨A,hA,hsub,ha⟩ := varphi C ι hi hv ho hb hH hs hc hq ((1/4)/L) (by positivity)
  obtain ⟨B,hB,_,hb'⟩ := scale_control C ι hv ho hb hs hq
    (by norm_num : (0 : ℝ) < 1/16) (by norm_num)
  obtain ⟨D,hD,_,hd⟩ := psi_small C ι hi hv hs hH
    (fun y hy ↦ (parts C (hb y hy)).2.2.1) (ψ := ψ) (fun x hx ↦ (hq x hx).2.1)
    (by norm_num : (0 : ℝ) < 1/32)
  obtain ⟨E,hE,he⟩ := C.toWidth.small_derivative 1 zero_lt_one
  have ht := C.toWidth.complete_family
  refine ⟨_,ht.interior_mem (ht.inter_mem hA (ht.inter_mem hB (ht.inter_mem hD hE))),
    isOpen_interior,interior_subset.trans (inter_subset_left.trans hsub),?_⟩
  intro y hy z hz
  obtain ⟨hy₁,hy₂,hy₃,hy₄⟩ := interior_subset hy
  have hy' := hv.1 (hsub hy₁)
  have hp := C.width.2.1 _ hy'
  have hφ := ((phi_regular C ψ hv.1 hc).contDiffAt ((ho.prod Metric.isOpen_ball).mem_nhds
    (show (y,z) ∈ W ×ˢ enlarged C from ⟨hsub hy₁,hz⟩))).differentiableAt (by norm_num)
  refine ⟨?_,?_,(hb' y hy₂ z hz).2.1.trans_lt (by norm_num)⟩
  · simp only [phi,shift,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left (hd y hy₃ z hz) hp.le).trans_lt (by linarith)
  · have h := ell_estimate C ψ hy' hz hφ ((he y hy' hy₄).trans_eq (mul_one _)) (ha y hy₁ z hz)
    change _ ≤ (1 / 4) / L * L at h
    rw [div_mul_cancel₀ _ hL.ne'] at h
    exact h.trans_lt (by norm_num)

#print axioms fixed_width

end DefinableGradient.NormalChart.Foot
