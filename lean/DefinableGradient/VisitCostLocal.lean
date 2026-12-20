module

public import DefinableGradient.VisitCostSum

/-! # Local cost of displacement on a block -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Cost
open Matrix OMinimal Formula Minimum Time NormalChart Blocks ScalarCounts

variable (C : Width) {p : ℕ+} {K c R τ s t : ℝ} {O H : Set ℝ}
  {z : ℝ → Point C.k} {j : ℝ → Point p} {α : Point p} {W : ℝ → ℝ}
  {f : Point (dim C.m C.k) → Point p}

/-- Lemma 3.37 (nri:debit, eq:s3-local-cost). Both stages of the local
cost inequality. Use the pointwise form of the uniform error bound. -/
theorem local_cost (hc : 0 < c) (hr : 0 < R) (ho : IsOpen O)
    (hz : ContDiffOn ℝ 1 z O) (hj : ContDiffOn ℝ 1 j O)
    (hvel : ∀ t ∈ O, deriv j t = f (C.x t))
    {l : ℕ+} (hst : s ≤ t) (hi : Icc s t ⊆ O) (ht : 0 < τ)
    (hI : Icc s t ∈ PieceBlocks C.J C.x (cells f) l)
    (herr : ∀ b ∈ Icc s t, ‖j b - α‖ + ‖z b - profile C b‖ ≤ τ)
    (hw : W t - W s ≤ -c * (∫ b in s..t, ‖deriv z b‖) + R * (∫ b in s..t, ‖deriv j b‖)) :
    W t - W s ≤ -c * ‖z t - z s‖ + 2 * R * p.val * l.val * τ ∧
      -c * ‖z t - z s‖ + 2 * R * p.val * l.val * τ ≤
        -c * ‖profile C t - profile C s‖ + 2 * (c + R * p.val * l.val) * τ := by
  obtain ⟨P,hP,hf,hl,hs⟩ := time_partition C hvel hi hI
  have he (b) (hb : b ∈ Icc s t) : ‖j b - α‖ ≤ τ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (herr b hb)
  have hcost := total_cost ho hj hi he hst ht hP hf hl hs
  have hu : uIcc s t ⊆ O := by rwa [uIcc_of_le hst]
  have hd (b) (hb : b ∈ uIcc s t) : DifferentiableAt ℝ z b :=
    (hz.contDiffAt (ho.mem_nhds (hu hb))).differentiableAt one_ne_zero
  have hlen : ‖z t - z s‖ ≤ ∫ b in s..t, ‖deriv z b‖ := by
    rw [← intervalIntegral.integral_deriv_eq_sub hd
      ((hz.continuousOn_deriv_of_isOpen ho le_rfl).mono hu).intervalIntegrable]
    exact intervalIntegral.norm_integral_le_integral_norm hst
  constructor
  · exact hw.trans (add_le_add (mul_le_mul_of_nonpos_left hlen (neg_nonpos.mpr hc.le))
      ((mul_le_mul_of_nonneg_left hcost hr.le).trans_eq (by ring)))
  have hdiff (b) (hb : b ∈ Icc s t) : dist (profile C b) (z b) ≤ τ := by
    rw [dist_comm,dist_eq_norm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (herr b hb)
  have hle : ‖profile C t - profile C s‖ ≤ ‖z t - z s‖ + 2 * τ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    linarith [dist_triangle (profile C t) (z t) (profile C s),
      dist_triangle_right (z t) (profile C s) (z s),
      hdiff s (left_mem_Icc.mpr hst),hdiff t (right_mem_Icc.mpr hst)]
  linarith [mul_le_mul_of_nonneg_left hle hc.le]

#print axioms local_cost

end DefinableGradient.Visits.Cost
