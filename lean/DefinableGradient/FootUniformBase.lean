module

public import DefinableGradient.FootGraphs

/-! # Uniform estimates after restriction to the disk -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)


/-- Lemma 3.13 (nri:glorder:dual, eq:disk:uniform-base). Combine
the width ratio, solution and derivative bounds on one family member. -/
theorem uniform_base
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
    {A} (hA : A ∈ C.family) :
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ E ∈ C.family, E ⊆ A ∧ ∀ y ∈ E, ∀ z ∈ C.D,
      (C.a y)⁻¹ * (‖phi C ψ (y, z) - y‖ + ‖fderiv ℝ (fun v ↦ phi C ψ (y, v)) z‖) +
      ‖fderiv ℝ (fun u ↦ phi C ψ (u, z)) y - 1‖ +
      |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| ≤ ε := by
  intro ε hε
  let t := ε / 4
  have ht : 0 < t := by unfold t; linarith [hε.1]
  obtain ⟨B,hB,_,hr⟩ := scale_control C ι hv ho hb hs hq ht (by unfold t; linarith [hε.2])
  obtain ⟨D,hD,_,hd⟩ := varphi C ι hi hv ho hb hH hs hc hq t ht
  obtain ⟨E,hE,_,he⟩ := psi_small C ι hi hv hs hH
    (fun y hy ↦ (parts C (hb y hy)).2.2.1) (ψ := ψ) (fun x hx ↦ (hq x hx).2.1) ht
  have hf := C.toWidth.complete_family
  refine ⟨_,hf.inter_mem hA (hf.inter_mem hB (hf.inter_mem hD hE)),inter_subset_left,?_⟩
  rintro y ⟨hy,hy₁,hy₂,hy₃⟩ z hz
  have hz' := disk_subset C hz
  have ha := C.width.2.1 _ (hA.1 hy)
  have h₁ := (hr _ hy₁ z hz').2.1
  have h₂ := hd _ hy₂ z hz'
  have h₃ : (C.a y)⁻¹ * ‖phi C ψ (y,z) - y‖ ≤ t := by
    rw [phi,shift,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le,
      inv_mul_cancel_left₀ ha.ne']
    exact he _ hy₃ z hz'
  rw [mul_add,show (1 : Point C.m →L[ℝ] Point C.m) = ContinuousLinearMap.id ℝ _ from rfl]
  linarith only [h₁,h₂,h₃,show 4 * t = ε by unfold t; ring]

#print axioms uniform_base

end DefinableGradient.NormalChart.Foot
