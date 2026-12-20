module

public import DefinableGradient.DiskMetricPartial

/-! # Mean value and horizontal derivative estimates for the chord -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:small-w), the mean value
bound for the chord on the one-width ball. -/
theorem chord_norm {y} (hy : y ∈ C.W) {z} (hz : z ∈ C.D) {H t : ℝ}
    (hb : ∀ u ∈ Metric.closedBall y (C.a y),
      u ∈ C.U ∧ ‖fderiv ℝ C.P u‖ ≤ H ∧ ‖fderiv ℝ C.P u - fderiv ℝ C.P y‖ ≤ t)
    (he : ‖C.b (y, z) - y‖ ≤ C.a y * t) : ‖w C (y, z)‖ ≤ H * t := by
  have ha := C.width.2.1 _ (C.baseW.1.1 hy)
  have h₀ := Metric.mem_closedBall_self (x := y) ha.le
  have hu : C.b (y,z) ∈ Metric.closedBall y (C.a y) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (root_ball C hy hz).2.le
  have hd (x) (hx : x ∈ Metric.closedBall y (C.a y)) :=
    ((Foot.graph_regular C.toDisk).1.contDiffAt
      (C.base.1.mem_nhds (hb x hx).1)).differentiableAt (by norm_num)
  have h := (convex_closedBall y (C.a y)).norm_image_sub_le_of_norm_fderiv_le
    hd (fun x hx ↦ (hb x hx).2.1) h₀ hu
  have hH := (norm_nonneg _).trans (hb y h₀).2.1
  rw [chord_eq C (show (y,z) ∈ C.W ×ˢ C.D from ⟨hy,hz⟩)]
  dsimp only
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha,mul_left_comm]
  exact h.trans (mul_le_mul_of_nonneg_left he hH)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:small-w), the weighted
base derivative after cancellation of the two DP terms. -/
theorem chord_horizontal {y} (hy : y ∈ C.W) {z} (hz : z ∈ C.D) {H t : ℝ}
    (hb : ∀ u ∈ Metric.closedBall y (C.a y),
      u ∈ C.U ∧ ‖fderiv ℝ C.P u‖ ≤ H ∧ ‖fderiv ℝ C.P u - fderiv ℝ C.P y‖ ≤ t)
    (ha : ‖gradient C.a y‖ ≤ 1)
    (hw : ‖w C (y, z)‖ ≤ H * t)
    (hd : ‖fderiv ℝ (fun x ↦ C.b (x, z)) y - 1‖ ≤ t) :
    C.a y * ‖fderiv ℝ (fun x ↦ w C (x, z)) y‖ ≤ H * t + t + H * t := by
  let A := fderiv ℝ C.P (C.b (y,z))
  let B := fderiv ℝ C.P y
  let D := fderiv ℝ (fun x ↦ C.b (x,z)) y
  have hu : C.b (y,z) ∈ Metric.closedBall y (C.a y) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (root_ball C hy hz).2.le
  obtain ⟨_,hA,hB⟩ := hb _ hu
  have h₁ : ‖A.comp D - B‖ ≤ H * t + t := by
    have he : A.comp D - B = A.comp (D - 1) + (A - B) := by
      rw [ContinuousLinearMap.comp_sub,show A.comp 1 = A from rfl]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add ((A.opNorm_comp_le _).trans
      (mul_le_mul hA hd (norm_nonneg _) ((norm_nonneg _).trans hA))) hB)
  rw [gradient,LinearIsometryEquiv.norm_map] at ha
  have h₂ : ‖(fderiv ℝ C.a y).smulRight (w C (y,z))‖ ≤ H * t := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hw
  rw [← Real.norm_of_nonneg (C.width.2.1 y (C.baseW.1.1 hy)).le,← norm_smul,
    (chord_derivatives C hy hz).1]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

#print axioms chord_norm
#print axioms chord_horizontal

end DefinableGradient.NormalChart.DiskMetric
