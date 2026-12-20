module

public import DefinableGradient.FootRadial
public import DefinableGradient.FootRatioError

/-! # Uniform radial derivative estimate on the closed interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)


/-- Lemma 3.13 (nri:glorder:dual, eq:disk:ratio). A single member
inside the previous open restriction works for all radii and all u
as quantified in the manuscript. -/
theorem ratio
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
    {Y} (hY : Y ∈ C.family) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ E ∈ C.family, E ⊆ Y ∧ ∀ y ∈ E, ∀ R ∈ Icc (0 : ℝ) (C.K + 1), ∀ u ∈ C.U,
      u = phi C ψ (y, R • C.e) →
      HasDerivAt (radial C ψ y) (C.a y * (C.a u)⁻¹ - C.a y * R * (C.a u ^ 2)⁻¹ *
        fderiv ℝ C.a u (fderiv ℝ (fun z ↦ phi C ψ (y, z)) (R • C.e) C.e)) R ∧
      |deriv (radial C ψ y) R - 1| ≤ ε := by
  let L := 2 + 4 * (C.K + 1)
  have hl : 2 ≤ L := by unfold L; linarith [C.hK]
  have hl' : 0 < L := zero_lt_two.trans_le hl
  let t := ε / L
  have ht : 0 < t := div_pos hε.1 hl'
  have ht' : t ≤ 1/2 := (div_le_iff₀ hl').mpr (by linarith [hε.2])
  obtain ⟨A,hA,hsub,h₁⟩ := scale_control C ι hv ho hb hs hq ht ht'
  obtain ⟨B,hB,_,h₂⟩ := varphi C ι hi hv ho hb hH hs hc hq 1 zero_lt_one
  have hf := C.toWidth.complete_family
  refine ⟨_,hf.inter_mem hY (hf.inter_mem hA hB),inter_subset_left,?_⟩
  rintro y ⟨_,hy₁,hy₂⟩ R hR u hu rfl
  have hz := axis_mem C hR
  have hx : (y,R • C.e) ∈ W ×ˢ enlarged C := ⟨hsub hy₁,hz⟩
  have hp := ((phi_regular C ψ hv.1 hc).contDiffAt
    ((ho.prod Metric.isOpen_ball).mem_nhds hx)).differentiableAt (by norm_num)
  have hd := radial_derivative C ψ hu rfl hp
  refine ⟨hd,?_⟩
  rw [hd.deriv]
  obtain ⟨_,hr,hg⟩ := h₁ y hy₁ _ hz
  have hz' := (le_add_of_nonneg_left (norm_nonneg _)).trans (h₂ y hy₂ _ hz)
  exact (ratio_error (C.width.2.1 _ (hv.1 (hsub hy₁))) (C.width.2.1 _ hu) hR
    (axis_norm C) ht' hr hg hz').trans_eq (mul_div_cancel₀ _ hl'.ne')

#print axioms ratio

end DefinableGradient.NormalChart.Foot
