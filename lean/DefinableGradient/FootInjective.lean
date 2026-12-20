module

public import DefinableGradient.FootHalf

/-! # Injectivity of the rescaled coordinate map -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual). Order the widths,
compare with the common physical center, then apply the mean value
estimate on the larger ball. -/
theorem theta_injective
    {W : Set (Point C.m)} (hw : W ⊆ C.U) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C))
    {Y} (hs : Y ⊆ W)
    (hf : ∀ y ∈ Y, ∀ z ∈ enlarged C,
      ‖phi C ψ (y, z) - y‖ < C.a y / 16 ∧
      ‖fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y - ContinuousLinearMap.id ℝ _‖ < 1 / 2 ∧
      |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| < 1 / 4)
    {A} (ha : A ⊆ Y)
    (hr : ∀ y ∈ A, ∀ u : Point C.m, ‖u - y‖ ≤ C.a y →
      u ∈ Y ∧ (C.K + 1) * C.a y < (C.K + 2) * C.a u) :
    InjOn (theta C ψ) (A ×ˢ C.D) := by
  have hordered (x x' : Point C.m × Point C.k) (hx : x ∈ A ×ˢ C.D) (hx' : x' ∈ A ×ˢ C.D)
      (he : theta C ψ x = theta C ψ x') (hle : C.a x'.1 ≤ C.a x.1) : x = x' := by
    rcases x with ⟨y,z⟩
    rcases x' with ⟨y',z'⟩
    change C.a y' ≤ C.a y at hle
    have hy := hw (hs (ha hx.1))
    have hy' := hw (hs (ha hx'.1))
    have hp := C.width.2.1 _ hy
    have h₁ : phi C ψ (y,z) = phi C ψ (y',z') := congrArg Prod.fst he
    have h₂ : C.a y • z = C.a y' • z' := congrArg Prod.snd he
    let v := C.a y • z
    have hl : ell C ψ (y,v) = ell C ψ (y',v) := by
      calc
        _ = phi C ψ (y,z) := ell_scale C ψ hy z
        _ = phi C ψ (y',z') := h₁
        _ = ell C ψ (y',C.a y' • z') := (ell_scale C ψ hy' z').symm
        _ = _ := by rw [← h₂]
    have h₃ := (hf y (ha hx.1) z (disk_subset C hx.2)).1
    have h₄ := (hf y' (ha hx'.1) z' (disk_subset C hx'.2)).1
    rw [← h₁] at h₄
    have hd : ‖y - y'‖ ≤ C.a y / 8 := by
      have ht := norm_sub_le_norm_sub_add_norm_sub y (phi C ψ (y,z)) y'
      rw [norm_sub_rev y (phi C ψ (y,z))] at ht
      linarith
    have hv : ‖v‖ < (C.K + 1) * C.a y := by
      have hz : z ∈ C.D := hx.2
      rw [C.disk,Metric.mem_ball,dist_zero_right] at hz
      unfold v
      rw [norm_smul,Real.norm_of_nonneg hp.le,mul_comm]
      exact mul_lt_mul_of_pos_right hz hp
    have hh (u) (hu : u ∈ Metric.closedBall y (C.a y)) :
        u ∈ Y ∧ ‖v‖ < (C.K + 2) * C.a u := by
      rw [Metric.mem_closedBall,dist_eq_norm] at hu
      have h := hr y hx.1 u hu
      exact ⟨h.1,hv.trans h.2⟩
    have hm := half_displacement C ψ hw ho hc hs hf (convex_closedBall _ _) hh
      (Metric.mem_closedBall_self hp.le)
      (show y' ∈ Metric.closedBall y (C.a y) by
        rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]; linarith)
    rw [hl,sub_sub_sub_cancel_right] at hm
    have hyy : y = y' := sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
    subst y'
    have hz := congrArg (fun w ↦ (C.a y)⁻¹ • w) h₂
    simp only [inv_smul_smul₀ hp.ne'] at hz
    exact Prod.ext rfl hz
  intro x hx x' hx' h
  rcases le_total (C.a x'.1) (C.a x.1) with hle|hle
  · exact hordered x x' hx hx' h hle
  · exact (hordered x' x hx' hx h.symm hle).symm

#print axioms theta_injective

end DefinableGradient.NormalChart.Foot
