module

public import DefinableGradient.AnnularTrajectory

/-!
# The transformed differential equation of Proposition 7.3

After applying the chain rule to the transformed trajectory, replace its
velocity by the negative metric gradient, substitute the oriented gradient
identity, and use the inverse of the new metric to recover the clock.
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.AnnularEnd
variable {S : OMinimal} {n : ℕ+} {U : Set (Point n)} {M : Point n → Mat n}
  {J : Set ℝ} {θ : ℝ → Point n} {z : ℝ} (d : AnnularEnd S (n := n) U M J θ z)

open Matrix

/-- Proposition 7.3 (nri:annular), inverse of the scaled metric in
eq:end-field. The two copies of Q cancel at each end by involutivity. -/
theorem field_inverse (hm : MetricValues U M) {y : Point n} (hy : y ∈ d.V)
    (hs : 0 < d.scale y) :
    (d.field y)⁻¹ = (d.scale y)⁻¹ • (d.Q y * (M (d.j y))⁻¹ * d.Q y) := by
  have hunit := isUnit_iff_ne_zero.mpr (hm _ hy.2).2.det_pos.ne'
  apply Matrix.inv_eq_right_inv
  rw [field, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (d.Q y) (d.Q y),
    d.Q_sq y hy, mul_one, Matrix.mul_assoc (d.Q y) (M (d.j y)),
    Matrix.mul_nonsing_inv _ hunit, mul_one, d.Q_sq y hy]

/-- Proposition 7.3 (nri:annular), second line of eq:end-speed. Substituting
the transformed gradient cancels Q² and one power of the radial factor. -/
theorem speed_middle (ho : IsOpen U) {F : Point n → ℝ} (hf : ContDiffOn ℝ 1 F U)
    {y : Point n} (hy : y ∈ d.V) :
    (z * ‖y‖ ^ (1 - d.v)) • toEuclideanLin (d.Q y) (-metricGradient M F (d.j y)) =
      -(‖y‖ ^ (2 * (1 - d.v))) • toEuclideanLin (d.Q y)
        (toEuclideanLin (M (d.j y))⁻¹ (toEuclideanLin (d.Q y) (gradient (d.G F) y))) := by
  have hpos : 0 < ‖y‖ ^ (1 - d.v) := by
    rcases hy.1 with hv | hne
    · simp [hv]
    · exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _
  have hpow : ‖y‖ ^ (2 * (1 - d.v)) = (‖y‖ ^ (1 - d.v)) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  have hinv : ‖y‖ ^ (d.v - 1) = (‖y‖ ^ (1 - d.v))⁻¹ := by
    rw [← Real.rpow_neg (norm_nonneg _), neg_sub]
  rw [metricGradient, map_neg, smul_neg, d.G_gradient ho hf hy, map_smul,
    ← Rotation.act_mul (d.Q y) (d.Q y), d.Q_sq y hy, Rotation.act_one, map_smul, map_smul,
    neg_smul, smul_smul, hpow, hinv]
  congr 2
  field_simp

/-- Proposition 7.3 (nri:annular), third line of eq:end-speed. The scale
in the clock cancels the reciprocal scale in the inverse metric. -/
theorem speed_last (hm : MetricValues U M) (F : Point n → ℝ)
    {r : ℝ} (hy : d.Y r ∈ d.V) (hs : 0 < d.scale (d.Y r)) :
    -(‖d.Y r‖ ^ (2 * (1 - d.v))) • toEuclideanLin (d.Q (d.Y r))
      (toEuclideanLin (M (d.j (d.Y r)))⁻¹ (toEuclideanLin (d.Q (d.Y r))
        (gradient (d.G F) (d.Y r)))) =
    (-d.clock r) • metricGradient d.field (d.G F) (d.Y r) := by
  rw [metricGradient, d.field_inverse hm hy hs, map_smul, LinearMap.smul_apply,
    smul_smul, clock, neg_mul, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one,
    Rotation.act_mul, Rotation.act_mul]

/-- Proposition 7.3 (nri:annular), eq:end-speed. Combine the three
equalities to obtain the transformed differential equation. -/
theorem Y_velocity (hz : IsSign z) (ho : IsOpen U) {F : Point n → ℝ}
    (hf : ContDiffOn ℝ 1 F U) (hm : MetricValues U M) (hmap : MapsTo θ J U)
    (hd : ∀ t ∈ J, HasDerivAt θ (-metricGradient M F (θ t)) t)
    (hsp : ∀ y ∈ d.V, 0 < d.scale y) (r : ℝ) (hr : r ∈ d.O) :
    HasDerivAt d.Y ((-d.clock r) • metricGradient d.field (d.G F) (d.Y r)) r := by
  have hy := d.Y_maps hz hmap hr
  have h := d.Y_deriv hr (hd _ (d.time_mem hz hr))
  rw [← (d.incidence hz r hr).1, d.speed_middle ho hf hy,
    d.speed_last hm F hy (hsp _ hy)] at h
  exact h

/-- Proposition 7.3 (nri:annular), the transformed flow used first in
Lemma 7.2 and then in Lemma 7.1. -/
theorem flow (hz : IsSign z) (ho : IsOpen U) {F : Point n → ℝ}
    (hf : ContDiffOn ℝ 1 F U) (hm : MetricValues U M) (hθ : ContDiffOn ℝ 1 θ J)
    (hmap : MapsTo θ J U) (hd : ∀ t ∈ J, HasDerivAt θ (-metricGradient M F (θ t)) t)
    (hne : d.O.Nonempty) (hop : IsOpen d.O) (hoc : d.O.OrdConnected)
    (hsc : ContinuousOn d.scale d.V) (hsp : ∀ y ∈ d.V, 0 < d.scale y) :
    OpenClockFlow d.O d.V (d.G F) d.field d.clock d.Y :=
  ⟨hne, hop, hoc, d.clock_cont hz hθ hmap hsc, d.clock_pos hz hmap hsp,
    d.Y_regular hz hθ, d.Y_maps hz hmap, d.Y_velocity hz ho hf hm hmap hd hsp⟩

#print axioms field_inverse
#print axioms speed_middle
#print axioms speed_last
#print axioms Y_velocity
#print axioms flow

end DefinableGradient.AnnularEnd
