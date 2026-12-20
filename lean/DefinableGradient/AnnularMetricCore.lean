module

public import DefinableGradient.AnnularData
public import DefinableGradient.AmbientMetric
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp

/-!
# Metric extension in Proposition 7.3

The trace ratio defines the metric on all of the transformed domain. On
the half-radius ball it agrees with the prescribed local metric, and the
bounds follow on the closure of the intersection by compactness.
-/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.AnnularEnd
variable {S : OMinimal} {n : ℕ+} {U : Set (Point n)} {M : Point n → Mat n}
  {J : Set ℝ} {θ : ℝ → Point n} {z : ℝ} (d : AnnularEnd S (n := n) U M J θ z)

/-- Proposition 7.3 (nri:annular), continuity of the radial truncation h in
equation eq:end-metric. Its denominator is at least one. -/
theorem h_cont : Continuous d.h := by
  have hc : Continuous (fun y : Point n ↦ max 1 (2 * d.ε⁻¹ * ‖y‖)) :=
    continuous_const.max (continuous_const.mul continuous_norm)
  exact (hc.inv₀ (fun y ↦ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')).smul
    continuous_id

/-- Proposition 7.3 (nri:annular), h takes values in the closed half-radius
ball, which lies inside the prescribed metric domain. -/
theorem h_mem (y : Point n) : d.h y ∈ Metric.ball 0 d.ε := by
  have he := d.hε
  let r := max 1 (2 * d.ε⁻¹ * ‖y‖)
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  refine Metric.closedBall_subset_ball (half_lt_self he) ?_
  rw [Metric.mem_closedBall, dist_zero_right, h, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr]
  calc
    ‖y‖ = (2 * d.ε⁻¹ * ‖y‖) * (d.ε / 2) := by field_simp
    _ ≤ r * (d.ε / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (half_pos he).le

/-- Proposition 7.3 (nri:annular), h acts as the identity on the smaller ball. -/
theorem h_small {y : Point n} (hy : y ∈ d.small) : d.h y = y := by
  have he := d.hε
  have hlt : ‖y‖ < d.ε / 2 := by simpa [small, Metric.mem_ball] using hy
  have hle : 2 * d.ε⁻¹ * ‖y‖ ≤ 1 := by
    calc
      _ ≤ 2 * d.ε⁻¹ * (d.ε / 2) :=
        mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ = 1 := by field_simp
  rw [h, max_eq_left hle, inv_one, one_smul]

/-- Proposition 7.3 (nri:annular), the smaller ball is inside the
original metric ball. -/
theorem small_subset : d.small ⊆ Metric.ball 0 d.ε :=
  Metric.ball_subset_ball (half_lt_self d.hε).le

/-- Proposition 7.3 (nri:annular), continuity, definability, positive
definiteness and the unchanged annular estimate on the half-radius ball. -/
theorem small_data :
    ContinuousOn d.N d.small ∧ S.DefMatrix d.small d.N ∧ MetricValues d.small d.N ∧
      AnnularBound (d := n) (U := d.small) (fun y ↦ d.N y.val) 0 d.L (d.ε / 2) d.β := by
  refine ⟨d.cont.mono d.small_subset, ?_,
    fun y hy ↦ d.metric y (d.small_subset hy), ?_⟩
  · exact S.defMap_subset n.pos (Nat.mul_pos n.pos n.pos) d.defN
      (S.defBall (n := n) 0 (half_pos d.hε)) d.small_subset
  · intro y w hy he hw
    exact d.annular ⟨y.val, d.small_subset y.property⟩ ⟨w.val, d.small_subset w.property⟩ hy
      (he.trans (half_lt_self d.hε)) hw

/-- Proposition 7.3 (nri:annular), the trace quotient in equation eq:end-metric
is continuous and positive on the transformed domain. -/
theorem scale_data (hc : ContinuousOn M U) (hm : MetricValues U M)
    (hj : ContinuousOn d.j d.V) :
    ContinuousOn d.scale d.V ∧ ∀ y ∈ d.V, 0 < d.scale y := by
  have ht : Continuous (fun A : Mat n ↦ A.trace) := continuous_id.matrix_trace
  have hnum := ht.comp_continuousOn (d.cont.comp d.h_cont.continuousOn
    (show MapsTo d.h d.V (Metric.ball 0 d.ε) from fun y _ ↦ d.h_mem y))
  have hden := ht.comp_continuousOn (hc.comp hj (fun _ hy ↦ hy.2))
  have hd (y : Point n) (hy : y ∈ d.V) : 0 < (M (d.j y)).trace :=
    (hm _ hy.2).2.trace_pos
  exact ⟨hnum.div hden (fun y hy ↦ (hd y hy).ne'), fun y hy ↦
    div_pos (d.metric _ (d.h_mem y)).2.trace_pos (hd y hy)⟩

/-- Proposition 7.3 (nri:annular), continuity in equation eq:end-field. -/
theorem field_continuous (hc : ContinuousOn M U) (hj : ContinuousOn d.j d.V)
    (hq : ContinuousOn d.Q d.V) (hl : ContinuousOn d.scale d.V) :
    ContinuousOn d.field d.V :=
  hl.smul ((hq.mul (hc.comp hj (fun _ hy ↦ hy.2))).mul hq)

/-- Proposition 7.3 (nri:annular), conjugation by a symmetric involution
followed by positive scaling preserves a symmetric positive definite metric. -/
theorem field_metric (hm : MetricValues U M)
    (hl : ∀ y ∈ d.V, 0 < d.scale y)
    (ht : ∀ y ∈ d.V, (d.Q y).transpose = d.Q y)
    (hsq : ∀ y ∈ d.V, d.Q y * d.Q y = 1) : MetricValues d.V d.field := by
  intro y hy
  obtain ⟨hs, hp⟩ := hm (d.j y) hy.2
  have hi : Function.Injective (d.Q y).mulVec := by
    intro a b hab
    have hab' := congrArg (d.Q y).mulVec hab
    simpa only [Matrix.mulVec_mulVec, hsq y hy, Matrix.one_mulVec] using hab'
  unfold field
  constructor
  · rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      ht y hy, ← hs, mul_assoc]
  · have hpos := hp.conjTranspose_mul_mul_same hi
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ht y hy] at hpos
    exact hpos.smul (hl y hy)

/-- Proposition 7.3 (nri:annular), unnormalize the trace identity on the
punctured ball using h(y)=y and positivity of the trace. -/
theorem field_eq_off {y : Point n} (hy : y ∈ d.V ∩ d.small) (hne : y ≠ 0) :
    d.field y = d.N y := by
  have hb := d.small_subset hy.2
  have he := d.conformal y hb hne hy.1.2
  rw [Matrix.mul_smul, Matrix.smul_mul] at he
  have ht := (d.metric _ hb).2.trace_pos
  unfold field scale j
  rw [d.h_small hy.2, div_eq_mul_inv, ← smul_smul, ← he, smul_smul,
    mul_inv_cancel₀ ht.ne', one_smul]

/-- Proposition 7.3 (nri:annular), extend equality to the entire open
intersection by density of its complement of the origin. -/
theorem field_eq (ho : IsOpen d.V) (hc : ContinuousOn d.field d.V) :
    EqOn d.field d.N (d.V ∩ d.small) := by
  have hd : Dense ({0}ᶜ : Set (Point n)) := dense_compl_singleton _
  have he : EqOn d.field d.N ((d.V ∩ d.small) ∩ {0}ᶜ) :=
    fun _ hy ↦ d.field_eq_off hy.1 hy.2
  exact he.of_subset_closure (hc.mono inter_subset_left)
    (d.small_data.1.mono inter_subset_right) inter_subset_left
    (hd.open_subset_closure_inter (ho.inter Metric.isOpen_ball))

/-- Proposition 7.3 (nri:annular), the matrix inverse is continuous wherever
the prescribed metric is positive definite. -/
theorem inverse_continuous : ContinuousOn (fun y ↦ (d.N y)⁻¹) (Metric.ball 0 d.ε) := by
  intro y hy
  have hd := (d.metric _ hy).2.det_pos
  have hi : ContinuousAt Ring.inverse (d.N y).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd.ne'
  exact (continuousAt_matrix_inv _ hi).comp_continuousWithinAt (d.cont y hy)

/-- Proposition 7.3 (nri:annular), bound both operator norms on the compact
closure of the local domain and transfer the bound to the extended field. -/
theorem field_bounded (he : EqOn d.field d.N (d.V ∩ d.small)) :
    ∃ k : ℝ, 0 < k ∧ ∀ y ∈ d.V ∩ d.small, ‖d.field y‖ + ‖(d.field y)⁻¹‖ ≤ k := by
  have hs : closure (d.V ∩ d.small) ⊆ Metric.closedBall 0 (d.ε / 2) :=
    closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall
  have hc : IsCompact (closure (d.V ∩ d.small)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hs
  have hb := hs.trans (Metric.closedBall_subset_ball (half_lt_self d.hε))
  have ht := (d.cont.norm.add d.inverse_continuous.norm).mono hb
  obtain ⟨k, hk⟩ := hc.bddAbove_image ht
  refine ⟨max 1 k, zero_lt_one.trans_le (le_max_left _ _), fun y hy ↦ ?_⟩
  rw [he hy]
  exact (hk (mem_image_of_mem _ (subset_closure hy))).trans (le_max_right _ _)

#print axioms h_cont
#print axioms h_mem
#print axioms h_small
#print axioms small_subset
#print axioms small_data
#print axioms scale_data
#print axioms field_continuous
#print axioms field_metric
#print axioms field_eq_off
#print axioms field_eq
#print axioms inverse_continuous
#print axioms field_bounded

end DefinableGradient.AnnularEnd

