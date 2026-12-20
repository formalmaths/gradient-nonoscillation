module

public import DefinableGradient.FootEll

/-! # Control of the width at the shifted point -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:fixed, eq:disk:ratio).
Reverse the width ratio controlled by eq:disk:small. -/
theorem reverse_scale {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ≤ 1 / 2)
    (h : |1 - b * a⁻¹| ≤ t) : |1 - a * b⁻¹| ≤ 2 * t := by
  have h₁ : a * b⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hb]
    rw [← div_eq_mul_inv] at h
    have h₂ : 1 / 2 ≤ b / a := by linarith [(abs_le.mp h).2]
    linarith [(le_div_iff₀ ha).mp h₂]
  have he : 1 - a * b⁻¹ = -(a * b⁻¹ * (1 - b * a⁻¹)) := by field_simp; ring
  rw [he,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < a * b⁻¹)]
  exact mul_le_mul h₁ h (abs_nonneg _) zero_le_two

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)


/-- Lemma 3.13 (nri:glorder:dual, eq:disk:fixed, eq:disk:ratio).
Read off the width ratio and the gradient at the shifted point. -/
theorem scale_control
    {W : Set (Point C.m)} (hv : W ∈ C.family) (ho : IsOpen W)
    {H : ℝ} (hb : ∀ y ∈ W,
      ‖fderiv ℝ C.P y‖ + ‖C.N y‖ + ‖C.M (C.P y)‖ + ‖(C.M (C.P y))⁻¹‖ +
      ‖(C.g y)⁻¹‖ + ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ H)
    (hs : W ⊆ base C)
    {ψ : Point C.m × Point C.k → Point C.m}
    (hq : ∀ x ∈ W ×ˢ enlarged C,
      (∀ s ∈ closedUnit C, residual C ι (x, s) = 0 ↔ s = ψ x) ∧
      ‖ψ x‖ ≤ 2 * ‖chartAction (C.g x.1)⁻¹ (residual C ι (x, 0))‖ ∧
      2 * ‖chartAction (C.g x.1)⁻¹ (residual C ι (x, 0))‖ ≤ 1 / 2 ∧
      (jacobian (fun t ↦ residual C ι (x, t)) (ψ x)).det ≠ 0 ∧
      ‖(jacobian (fun t ↦ residual C ι (x, t)) (ψ x))⁻¹‖ ≤ 2 * H)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    ∃ E ∈ C.family, E ⊆ W ∧ ∀ y ∈ E, ∀ z ∈ enlarged C,
      phi C ψ (y, z) ∈ C.U ∧ |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| ≤ 2 * t ∧
      ‖fderiv ℝ C.a (phi C ψ (y, z))‖ ≤ t := by
  have hu (x) (hx : x ∈ W ×ˢ enlarged C) : ψ x ∈ closedUnit C := by
    rw [closedUnit,Metric.mem_closedBall,dist_zero_right]
    have hh := (hq x hx).2
    exact (hh.1.trans hh.2.1).trans (by norm_num)
  obtain ⟨E,hE,hsub,he⟩ := small C hv ho hb t ⟨ht,ht'.trans_lt (by norm_num)⟩
  refine ⟨E,hE,hsub,fun y hy z hz ↦ ?_⟩
  have hs' := hu (y,z) ⟨hsub hy,hz⟩
  have hu' : phi C ψ (y,z) ∈ C.U :=
    (domain C).2.2 _ (hs (hsub hy)) _ (Metric.closedBall_subset_ball one_lt_two hs')
  have ha := C.width.2.1 y (hv.1 (hsub hy))
  have h := he y hy _ hs' _ hu' rfl
  have h' := (le_add_of_nonneg_right (by positivity)).trans h
  refine ⟨hu',reverse_scale ha (C.width.2.1 _ hu') ht' ?_,?_⟩
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans h')
  · rw [gradient,LinearIsometryEquiv.norm_map] at h'
    exact (le_add_of_nonneg_left (by positivity)).trans h'

#print axioms reverse_scale
#print axioms scale_control

end DefinableGradient.NormalChart.Foot
