module

public import DefinableGradient.FootCoverBall

/-! # Coverage of the physical disk of radius K times the width -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual). Choose the
member independently of v. Undo the scaling at the fixed point. -/
theorem cover
    {W : Set (Point C.m)} (hw : W ⊆ C.U) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C))
    {Y} (hs : Y ⊆ W)
    (hf : ∀ y ∈ Y, ∀ z ∈ enlarged C,
      ‖phi C ψ (y, z) - y‖ < C.a y / 16 ∧
      ‖fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y - ContinuousLinearMap.id ℝ _‖ < 1 / 2 ∧
      |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| < 1 / 4)
    {A} (hA : A ∈ C.family) (ha : A ⊆ Y) :
    ∃ E ∈ C.family, ∀ u ∈ E, ∀ v, ‖v‖ ≤ C.K * C.a u →
      (u, v) ∈ theta C ψ '' (A ×ˢ C.D) := by
  obtain ⟨E,hE,_,he⟩ := reserve_ball C hA (zero_lt_one.trans_le C.hK)
  refine ⟨E,hE,fun u hu v hv ↦ ?_⟩
  have hp := C.width.2.1 _ (hE.1 hu)
  have hh (y) (hy : y ∈ Metric.closedBall u (C.a u / 4)) :
      y ∈ A ∧ ‖v‖ < (C.K + 1) * C.a y := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    have h := he u hu y (by linarith)
    exact ⟨h.1,hv.trans_lt h.2⟩
  have ht (y) (hy : y ∈ Metric.closedBall u (C.a u / 4)) :
      y ∈ Y ∧ ‖v‖ < (C.K + 2) * C.a y := by
    obtain ⟨hy',hv'⟩ := hh _ hy
    exact ⟨ha hy',hv'.trans (mul_lt_mul_of_pos_right (by linarith)
      (C.width.2.1 _ (hA.1 hy')))⟩
  obtain ⟨y,hy,hfix⟩ := cover_ball C ψ hw ho hc hs hf (hE.1 hu) v ht
  have h₁ := (hh _ hy).1
  have hy' := hA.1 h₁
  refine ⟨(y,(C.a y)⁻¹ • v),⟨h₁,?_⟩,Prod.ext hfix (smul_inv_smul₀ (C.width.2.1 _ hy').ne' v)⟩
  rw [C.disk]
  exact rescale_mem C hy' (hh _ hy).2

#print axioms cover

end DefinableGradient.NormalChart.Foot
