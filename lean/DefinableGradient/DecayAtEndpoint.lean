module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Decay at the endpoint

Definitions 2.3(i,iii) and 2.4, and Lemma 2.5 of
*Non-oscillation of gradient trajectories for definable potentials*.
Source labels `def:euclidean`, `def:annular`, `lem:at-origin`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace DefinableGradient

/-- 2.3 (def:euclidean). The Euclidean space of dimension `d`, including dimension zero. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- 2.3 (def:euclidean). Square real matrices, used here with the Euclidean operator norm. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- 2.3 (def:euclidean). Definition 2.3(i), with coordinates indexed by `Fin d`. -/
theorem vector_norm_eq {d : ℕ} (v : Point d) :
    ‖v‖ = Real.sqrt (∑ i, v i ^ 2) := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

/-- 2.3 (def:euclidean). Definition 2.3(iii). The matrix norm in this file is the supremum
of the Euclidean output norm over the closed Euclidean unit ball. -/
theorem matrix_norm_eq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    ‖A‖ = sSup ((fun w : Point b ↦ ‖Matrix.toEuclideanLin A w‖) ''
      Metric.closedBall 0 1) := by
  exact (A.toEuclideanLin.toContinuousLinearMap.sSup_unitClosedBall_eq_norm).symm

variable {d : ℕ+} {p : Point d} {L ε α : ℝ}

/-- 2.4 (def:annular). Definition 2.4, equation (2.1). The parameter ranges, openness of
the domain and membership of the center are supplied at the use site. -/
def AnnularBound {U : Set (Point d)} (M : U → Mat d) (p : Point d) (L ε α : ℝ) : Prop :=
  ∀ z w : U, 0 < ‖z.val - p‖ → ‖z.val - p‖ < ε →
    2 * ‖z.val - w.val‖ ≤ ‖z.val - p‖ →
    ‖M z - M w‖ ≤ L * ‖z.val - p‖ ^ (α - 1) * ‖z.val - w.val‖

/-- 2.5 (lem:at-origin). Lemma 2.5(i). Lowering the exponent on radii below one. -/
theorem annularBound_smaller {M : ↥(Metric.ball p ε) → Mat d}
    (hL : 0 < L) (hε : ε ≤ 1) (hM : AnnularBound M p L ε α)
    {β : ℚ} (hβα : (β : ℝ) ≤ α) :
    AnnularBound M p L ε (β : ℝ) := by
  intro z w hz hze hzw
  refine (hM z w hz hze hzw).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hz (hze.le.trans hε)
      (sub_le_sub_right hβα 1)) hL.le) (norm_nonneg _)

/-- 2.5 (lem:at-origin). The paper's points $y_i = p + 2^{-i}(z-p)$, including the domain proof. -/
def dyadic (z : ↥(Metric.ball p ε)) (i : ℕ) : ↥(Metric.ball p ε) :=
  ⟨p + ((2 : ℝ)⁻¹ ^ i) • (z.val - p), by
    have hz := z.property
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))) hz⟩

/-- 2.5 (lem:at-origin). The two radial identities in the second step of the proof. -/
theorem dyadic_geometry (z : ↥(Metric.ball p ε)) (i : ℕ) :
    ‖(dyadic z i).val - p‖ = (2 : ℝ)⁻¹ ^ i * ‖z.val - p‖ ∧
    2 * ‖(dyadic z i).val - (dyadic z (i + 1)).val‖ = ‖(dyadic z i).val - p‖ := by
  have hr : ‖(dyadic z i).val - p‖ = (2 : ℝ)⁻¹ ^ i * ‖z.val - p‖ := by
    simp only [dyadic, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity :
      0 ≤ (2 : ℝ)⁻¹ ^ i)]
  refine ⟨hr, ?_⟩
  have hstep : (dyadic z i).val - (dyadic z (i + 1)).val =
      (2 : ℝ)⁻¹ • ((dyadic z i).val - p) := by
    simp only [dyadic, pow_succ]
    module
  rw [hstep, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  ring

/-- 2.5 (lem:at-origin). One increment in equation (2.2). At the center the sequence is constant,
so the annular estimate is only applied to a strictly positive radius. -/
theorem dyadic_step {M : ↥(Metric.ball p ε) → Mat d} {β : ℚ}
    (hL : 0 < L) (hM : AnnularBound M p L ε (β : ℝ))
    (z : ↥(Metric.ball p ε)) (i : ℕ) :
    ‖M (dyadic z i) - M (dyadic z (i + 1))‖ ≤
      (2 : ℝ)⁻¹ * L * ‖z.val - p‖ ^ (β : ℝ) * ((2 : ℝ) ^ (-(β : ℝ))) ^ i := by
  by_cases hz : z.val = p
  · have hy : ∀ j, dyadic z j = z := by
      intro j
      apply Subtype.ext
      simp [dyadic, hz]
    rw [hy, hy, sub_self, norm_zero]
    positivity
  obtain ⟨hr, hstep⟩ := dyadic_geometry z i
  have hpos : 0 < ‖(dyadic z i).val - p‖ := by
    rw [hr]
    exact mul_pos (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  have hlt : ‖(dyadic z i).val - p‖ < ε := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp (dyadic z i).property
  have hhalf : ‖(dyadic z i).val - (dyadic z (i + 1)).val‖ =
      ‖(dyadic z i).val - p‖ / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    exact hstep
  calc
    _ ≤ L * ‖(dyadic z i).val - p‖ ^ ((β : ℝ) - 1) *
          ‖(dyadic z i).val - (dyadic z (i + 1)).val‖ :=
      hM _ _ hpos hlt hstep.le
    _ = (2 : ℝ)⁻¹ * L * ‖(dyadic z i).val - p‖ ^ (β : ℝ) := by
      rw [hhalf, Real.rpow_sub_one hpos.ne']
      field_simp
    _ = _ := by
      rw [hr, Real.mul_rpow (by positivity) (norm_nonneg _),
        ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)⁻¹), mul_comm (i : ℝ),
        Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
        Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
      ring

/-- 2.5 (lem:at-origin). Both inequalities of (2.2), also valid for the empty sum. -/
theorem dyadic_estimate {M : ↥(Metric.ball p ε) → Mat d} {β : ℚ}
    (hL : 0 < L) (hM : AnnularBound M p L ε (β : ℝ))
    (z : ↥(Metric.ball p ε)) (j : ℕ) :
    ‖M z - M (dyadic z j)‖ ≤
      ∑ i ∈ Finset.range j, ‖M (dyadic z i) - M (dyadic z (i + 1))‖ ∧
    (∑ i ∈ Finset.range j, ‖M (dyadic z i) - M (dyadic z (i + 1))‖) ≤
      (2 : ℝ)⁻¹ * L * ‖z.val - p‖ ^ (β : ℝ) *
        ∑ i ∈ Finset.range j, ((2 : ℝ) ^ (-(β : ℝ))) ^ i := by
  have hy0 : dyadic z 0 = z := by
    apply Subtype.ext
    simp [dyadic]
  constructor
  · simpa only [dist_eq_norm, hy0] using
      dist_le_range_sum_dist (fun i ↦ M (dyadic z i)) j
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ dyadic_step hL hM z i

/-- 2.5 (lem:at-origin). The dyadic points converge within the ball. -/
theorem dyadic_tendsto (hε : 0 < ε) (z : ↥(Metric.ball p ε)) :
    Tendsto (dyadic z) atTop (𝓝 (⟨p, Metric.mem_ball_self hε⟩ : ↥(Metric.ball p ε))) := by
  rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun i ↦ ‖(dyadic z i).val - p‖) atTop (𝓝 0)
  simp_rw [fun i ↦ (dyadic_geometry z i).1]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)
  simpa only [zero_mul] using ht.mul_const ‖z.val - p‖

/-- 2.5 (lem:at-origin). Lemma 2.5(ii), after the exponent has been lowered in part (i). -/
theorem annular_decay (hL : 0 < L) (hε : 0 < ε)
    (M : C(↥(Metric.ball p ε), Mat d)) {β : ℚ} (hβ : 0 < β)
    (hM : AnnularBound M p L ε (β : ℝ)) (z : ↥(Metric.ball p ε)) :
    ‖M z - M ⟨p, Metric.mem_ball_self hε⟩‖ ≤
      (2 * (1 - (2 : ℝ) ^ (-(β : ℝ))))⁻¹ * L * ‖z.val - p‖ ^ (β : ℝ) := by
  have hfinite (j : ℕ) := (dyadic_estimate hL hM z j).1.trans (dyadic_estimate hL hM z j).2
  -- The geometric ratio is strictly between zero and one.
  have hb : 0 < (β : ℝ) := by exact_mod_cast hβ
  have hq : 0 < (2 : ℝ) ^ (-(β : ℝ)) := by positivity
  have hq' : (2 : ℝ) ^ (-(β : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hb)
  have hsum := (hasSum_geometric_of_lt_one hq.le hq').tendsto_sum_nat
  -- Continuity supplies the limit of the left side of (2.2).
  have hlim := M.continuous.continuousAt.tendsto.comp (dyadic_tendsto hε z)
  calc
    _ ≤ (2 : ℝ)⁻¹ * L * ‖z.val - p‖ ^ (β : ℝ) * (1 - (2 : ℝ) ^ (-(β : ℝ)))⁻¹ :=
      le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hlim |>.norm)
        (hsum.const_mul _) hfinite
    _ = _ := by
      rw [mul_inv_rev]
      ring

/-- 2.5 (lem:at-origin). Decay at the endpoint, both conclusions. -/
theorem decay_at_endpoint (d : ℕ+) (p : Point d) (L ε α : ℝ)
    (hL : 0 < L) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (_hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (M : C(↥(Metric.ball p ε), Mat d)) (hM : AnnularBound M p L ε α) :
    ∀ β : ℚ, 0 < β → (β : ℝ) ≤ α →
      AnnularBound M p L ε (β : ℝ) ∧
      ∀ z : ↥(Metric.ball p ε), ‖M z - M ⟨p, Metric.mem_ball_self hε.1⟩‖ ≤
        (2 * (1 - (2 : ℝ) ^ (-(β : ℝ))))⁻¹ * L * ‖z.val - p‖ ^ (β : ℝ) := by
  intro β hβ hβα
  have hsmaller := annularBound_smaller hL hε.2 hM hβα
  exact ⟨hsmaller, annular_decay hL hε.1 M hβ hsmaller⟩

#print axioms Point
#print axioms Mat
#print axioms vector_norm_eq
#print axioms matrix_norm_eq
#print axioms AnnularBound
#print axioms annularBound_smaller
#print axioms dyadic
#print axioms dyadic_geometry
#print axioms dyadic_step
#print axioms dyadic_estimate
#print axioms dyadic_tendsto
#print axioms annular_decay
#print axioms decay_at_endpoint

end DefinableGradient
