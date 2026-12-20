module

public import DefinableGradient.FootPhiEstimate

/-! # Uniform derivative estimates for the base coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)


/-- Lemma 3.13 (nri:glorder:dual, eq:disk:varphi), both estimates
uniform on the entire enlarged disk with the indicated width scaling. -/
theorem varphi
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
      ‖(jacobian (fun t ↦ residual C ι (x, t)) (ψ x))⁻¹‖ ≤ 2 * H)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ E ∈ C.family, E ⊆ W ∧ ∀ y ∈ E, ∀ z ∈ enlarged C,
      ‖fderiv ℝ (fun x ↦ phi C ψ (x, z)) y - ContinuousLinearMap.id ℝ _‖ +
      (C.a y)⁻¹ * ‖fderiv ℝ (fun r ↦ phi C ψ (y, r)) z‖ ≤ ε := by
  let L := 2 * H + 1 + 2 * H * (C.K + 2)
  have hh := zero_lt_one.trans_le hH
  have hK := zero_lt_one.trans_le C.hK
  have hL : 0 < L := by unfold L; positivity
  let t := ε / L
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨D,hD,hsub,hf⟩ := partial_base C ι hi hv ho hb hH hs t ht
  obtain ⟨E,hE,ha⟩ := C.toWidth.small_derivative t ht
  have hu (x) (hx : x ∈ W ×ˢ enlarged C) : ψ x ∈ closedUnit C := by
    rw [closedUnit,Metric.mem_closedBall,dist_zero_right]
    have hh := (hq x hx).2
    exact (hh.1.trans hh.2.1).trans (by norm_num)
  have he (x) (hx : x ∈ W ×ˢ enlarged C) : residual C ι (x,ψ x) = 0 :=
    ((hq x hx).1 _ (hu _ hx)).mpr rfl
  refine ⟨_,C.toWidth.complete_family.inter_mem hD hE,inter_subset_left.trans hsub,?_⟩
  rintro y ⟨hy,hy'⟩ z hz
  have hx : (y,z) ∈ W ×ˢ enlarged C := ⟨hsub hy,hz⟩
  have h := (hq (y,z) hx).2.2.2
  have hd : ‖fderiv ℝ C.a y‖ ≤ t := (ha _ (hv.1 (hsub hy)) hy').trans_eq (mul_one _)
  refine (phi_estimate C ι hi ho hc he (hsub hy) (hs (hsub hy)) hz (hu _ hx) hH h.1 h.2
    hd (hf y hy z hz _ (hu _ hx))).trans_eq ?_
  exact mul_div_cancel₀ _ hL.ne'

#print axioms varphi

end DefinableGradient.NormalChart.Foot
