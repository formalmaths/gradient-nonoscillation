module

public import DefinableGradient.FootReserveBall

/-! # One open member for all four reserve conditions -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)


/-- Lemma 3.13 (nri:glorder:dual, eq:disk:reserve). Disk inclusion. -/
theorem disk_subset : C.D ⊆ enlarged C := by
  rw [C.disk]
  exact Metric.ball_subset_ball (by linarith : C.K + 1 ≤ C.K + 2)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:reserve). Intersect the
restrictions for the width, the collar, and the radial derivative.
Here W, Y and A correspond to 𝔚, 𝔜 and W in the manuscript. -/
theorem reserve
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
    ∃ Y ∈ C.family, IsOpen Y ∧ Y ⊆ W ∧
    (∀ y ∈ Y, ∀ z ∈ enlarged C,
      ‖phi C ψ (y, z) - y‖ < C.a y / 16 ∧
      ‖fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y - ContinuousLinearMap.id ℝ _‖ < 1 / 2 ∧
      |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| < 1 / 4) ∧
    ∃ A ∈ C.family, IsOpen A ∧ A ⊆ Y ∧ ∀ y ∈ A,
      (∀ u : Point C.m, ‖u - y‖ ≤ C.a y → u ∈ Y ∧ (C.K + 1) * C.a y < (C.K + 2) * C.a u) ∧
      (∀ z ∈ C.D, (phi C ψ (y, z), C.a y • z) ∈ C.T) ∧
      ∀ R ∈ Icc (0 : ℝ) (C.K + 1), 1 / 2 < deriv (radial C ψ y) R := by
  obtain ⟨Y,hY,hyopen,hsub,hfix⟩ := fixed_width C ι hi hv ho hb hH hs hc hq
  obtain ⟨B,hB,hbY,hball⟩ := reserve_ball C hY (by linarith [C.hK] : 0 < C.K + 1)
  obtain ⟨D,hD,hd⟩ := reserve_collar C
  obtain ⟨E,hE,_,he⟩ := ratio C ι hi hv ho hb hH hs hc hq hY (1/4) (by constructor <;> norm_num)
  have ht := C.toWidth.complete_family
  refine ⟨Y,hY,hyopen,hsub,hfix,_,ht.interior_mem (ht.inter_mem hB (ht.inter_mem hD hE)),
    isOpen_interior,interior_subset.trans (inter_subset_left.trans hbY),?_⟩
  intro y hy
  obtain ⟨hy₁,hy₂,hy₃⟩ := interior_subset hy
  have hy' := hsub (hbY hy₁)
  have hp := C.width.2.1 y (hv.1 hy')
  have hu (z) (hz : z ∈ enlarged C) : ‖phi C ψ (y,z) - y‖ ≤ C.a y :=
    (hfix y (hbY hy₁) z hz).1.le.trans (by linarith)
  have hu' (z) (hz : z ∈ enlarged C) : phi C ψ (y,z) ∈ C.U :=
    hY.1 (hball _ hy₁ _ (hu z hz)).1
  refine ⟨?_,fun z hz ↦ hd _ hy₂ _ (hu' _ (disk_subset C hz)) (hu _ (disk_subset C hz)) z hz,?_⟩
  · intro u h
    simpa only [show C.K + 1 + 1 = C.K + 2 by ring] using hball y hy₁ u h
  · intro R hR
    have h := (he _ hy₃ _ hR _ (hu' _ (axis_mem C hR)) rfl).2
    linarith [(abs_le.mp h).1]

#print axioms disk_subset
#print axioms reserve

end DefinableGradient.NormalChart.Foot
