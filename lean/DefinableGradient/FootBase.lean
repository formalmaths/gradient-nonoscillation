module

public import DefinableGradient.FootBaseEstimate

/-! # Uniform weighted bound on the base derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)


/-- Lemma 3.13 (nri:glorder:dual). Uniform smallness
of the base derivative of the equation multiplied by the width. -/
theorem partial_base
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    {V : Set (Point C.m)} (hv : V ∈ C.family) (ho : IsOpen V)
    {H : ℝ} (hb : ∀ y ∈ V,
      ‖fderiv ℝ C.P y‖ + ‖C.N y‖ + ‖C.M (C.P y)‖ + ‖(C.M (C.P y))⁻¹‖ +
      ‖(C.g y)⁻¹‖ + ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ H)
    (hH : 1 ≤ H) (hs : V ⊆ base C) (ε : ℝ) (hε : 0 < ε) :
    ∃ E ∈ C.family, E ⊆ V ∧ ∀ y ∈ E, ∀ z ∈ enlarged C, ∀ s ∈ closedUnit C,
      C.a y * ‖fderiv ℝ (fun x ↦ residual C ι ((x, z), s)) y‖ ≤ ε := by
  obtain ⟨B,hB,hch⟩ := chord_bound C ι hi
  let R := (H * (H * (1 + (H + 1) + B) + B) + H * B + (1 + (C.K + 2) ^ 2 + B * (H * B)) +
        B * (H * (1 + (H + 1) + B) + B) + (1 + (H + 1) + B) * (H * B))
  have hh := zero_lt_one.trans_le hH
  have hR : 0 < R := by unfold R; positivity
  let t := min (1/2) (ε/R)
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by unfold t; positivity,(min_le_left _ _).trans_lt (by norm_num)⟩
  obtain ⟨E,hE,hsub,hsm⟩ := small C hv ho hb t ht
  refine ⟨E,hE,hsub,fun y hy z hz s hu ↦ ?_⟩
  have hy' := hs (hsub hy)
  have ha := C.width.2.1 _ hy'.1
  obtain ⟨hp,hm,_⟩ := parts C (hb y (hsub hy))
  have hd : ‖fderiv ℝ C.P (shift C y s) - fderiv ℝ C.P y‖ ≤ t := by
    have hs' := (domain C).2.2 _ hy' s (Metric.closedBall_subset_ball one_lt_two hu)
    have h := hsm y hy s hu _ hs' rfl
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans
        ((le_add_of_nonneg_right (by positivity)).trans h))
  have h := hsm y hy 0 (Metric.mem_closedBall_self zero_le_one) y hy'.1
    (by simp [shift])
  have hg : ‖gradient C.a y‖ ≤ t :=
    (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (abs_nonneg _))).trans
      ((le_add_of_nonneg_right (by positivity)).trans h)
  have h' := (le_add_of_nonneg_left (add_nonneg
    (add_nonneg (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _))).trans h
  refine (base_estimate C ι hi hy' hz hu ht.2.le hp hm (hch y hy' z hz s hu) hd hg
    ?_ ?_ ?_).trans ?_
  · exact (mul_le_mul_of_nonneg_left (by
      apply le_add_of_le_of_nonneg _ (norm_nonneg _)
      apply le_add_of_le_of_nonneg _ (norm_nonneg _)
      exact le_add_of_nonneg_right (norm_nonneg _)) ha.le).trans h'
  · exact (mul_le_mul_of_nonneg_left (by
      apply le_add_of_le_of_nonneg _ (norm_nonneg _)
      exact le_add_of_nonneg_left (by positivity)) ha.le).trans h'
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) ha.le).trans h'
  · change R * t ≤ ε
    rw [mul_comm]
    exact (le_div_iff₀ hR).mp (min_le_right _ _)

#print axioms partial_base

end DefinableGradient.NormalChart.Foot
