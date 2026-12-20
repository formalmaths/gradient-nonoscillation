module

public import DefinableGradient.FootDifference

/-! # Uniform displacement Jacobian control -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:jac-uniform), uniform convergence
of the displacement Jacobian to g, with all variables on the enlarged box. -/
theorem jac_uniform
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    {V : Set (Point C.m)} (hv : V ∈ C.family) (ho : IsOpen V)
    {H : ℝ} (hb : ∀ y ∈ V,
      ‖fderiv ℝ C.P y‖ + ‖C.N y‖ + ‖C.M (C.P y)‖ + ‖(C.M (C.P y))⁻¹‖ +
      ‖(C.g y)⁻¹‖ + ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ H)
    (hH : 1 ≤ H) (hs : V ⊆ base C) (ε : ℝ) (hε : 0 < ε) :
    ∃ E ∈ C.family, E ⊆ V ∧ ∀ y ∈ E, ∀ z ∈ enlarged C, ∀ s ∈ closedUnit C,
      ‖jacobian (fun t ↦ residual C ι ((y, z), t)) s - C.g y‖ ≤ ε := by
  obtain ⟨B,hB,hch⟩ := chord_bound C ι hi
  let R := H * H + B * H * (H + 1)
  have hH' := zero_lt_one.trans_le hH
  have hR : 0 < R := by unfold R; positivity
  let t := min (1/2) (ε/R)
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by unfold t; positivity,(min_le_left _ _).trans_lt (by norm_num)⟩
  obtain ⟨D,hD,hsub,hsm⟩ := small C hv ho hb t ht
  obtain ⟨W,hW,hw⟩ := C.toWidth.small_derivative t ht.1
  refine ⟨_,C.toWidth.complete_family.inter_mem hD hW,
    inter_subset_left.trans hsub,?_⟩
  rintro y ⟨hy,hy'⟩ z hz s hunit
  have hy₀ := hs (hsub hy)
  have hyu := hv.1 (hsub hy)
  have hu := (domain C).2.2 _ hy₀ s (Metric.closedBall_subset_ball one_lt_two hunit)
  obtain ⟨h₁,h₂,_⟩ := parts C (hb _ (hsub hy))
  have hp : ‖gradient C.a y‖ ≤ t := by
    rw [gradient,LinearIsometryEquiv.norm_map]
    exact (hw y hyu hy').trans_eq (mul_one _)
  have hq : ‖jacobian C.P (shift C y s) - jacobian C.P y‖ ≤ t := by
    rw [jac_sub_norm]
    have ht' := hsm _ hy s hunit _ hu rfl
    have ha := C.width.2.1 _ hyu
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans
        ((le_add_of_nonneg_right (by positivity)).trans ht'))
  have hj : ‖jacobian C.P y‖ ≤ H := (FrameSmooth.jac_norm _ _).trans_le h₁
  have h := jac C ι hi hy₀ hz hunit
  rw [h.1,h.2,C.frozen hyu,C.metric _ hyu]
  refine (jac_error hH hB ht hj h₂ hq hp (hch y hy₀ z hz s hunit)).trans ?_
  change R * t ≤ ε
  rw [mul_comm]
  exact (le_div_iff₀ hR).mp (min_le_right _ _)

#print axioms jac_uniform

end DefinableGradient.NormalChart.Foot
