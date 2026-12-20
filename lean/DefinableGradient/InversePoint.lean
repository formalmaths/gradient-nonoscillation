module

public import DefinableGradient.InverseNewton
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Variable-radius inversion at a single target -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

open Matrix
variable {n : ℕ} {H d : ℝ} {S : Mat n} {f : Point n → Point n} {c z : Point n}

/-- Lemma 2.45 (nri:s2:inverse), eq:chart:unique and eq:chart:quadratic.
The second use of the mean value inequality is on the smaller closed ball. -/
theorem inverse_point (hs : S.det ≠ 0) (hi : ‖S⁻¹‖ ≤ H) (hH : 1 ≤ H) (hd : 0 < d)
    (hz : ‖z - f c‖ < ((4 * H)⁻¹ * (8 * H ^ 2)⁻¹) * d)
    (hf : ∀ q, ‖q - c‖ ≤ (8 * H ^ 2)⁻¹ * d →
      DifferentiableAt ℝ f q ∧ ‖fderiv ℝ f q - (toEuclideanLin S).toContinuousLinearMap‖ ≤
        4 * H * d⁻¹ * ‖q - c‖) :
    ∃ x, ‖x - c‖ < (8 * H ^ 2)⁻¹ * d ∧ f x = z ∧
      (∀ q, ‖q - c‖ < (8 * H ^ 2)⁻¹ * d → f q = z → q = x) ∧
      Function.Injective (fderiv ℝ f x) ∧ ‖x - c‖ ≤ 2 * H * ‖z - f c‖ ∧
      ‖x - c - toEuclideanLin S⁻¹ (z - f c)‖ ≤ 16 * H ^ 4 * d⁻¹ * ‖z - f c‖^2 := by
  let r := (8 * H ^ 2)⁻¹ * d
  let T := newton S f z
  have hp : 0 < H := zero_lt_one.trans_le hH
  have hr : 0 < r := by unfold r; positivity
  have hsmall : H * ‖z - f c‖ < r / 4 := by
    refine (mul_lt_mul_of_pos_left hz hp).trans_eq ?_
    unfold r
    field_simp
  have hball (q) (hq : q ∈ Metric.closedBall c r) :
      DifferentiableAt ℝ T q ∧ ‖fderiv ℝ T q‖ ≤ 4 * H ^ 2 * d⁻¹ * ‖q - c‖ ∧
      ‖fderiv ℝ T q‖ ≤ 1 / 2 ∧ Function.Injective (fderiv ℝ f q) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    obtain ⟨h1,h2⟩ := hf q hq
    obtain ⟨ht,hb,hin⟩ := newton_bound (z := z) hs hi q h1 h2
    have hh : ‖fderiv ℝ T q‖ ≤ 1 / 2 := by
      refine (hb.trans (mul_le_mul_of_nonneg_left hq (by positivity))).trans_eq ?_
      unfold r
      field_simp
      ring
    exact ⟨ht,hb,hh,hin hh⟩
  have hcon (x) (hx : x ∈ Metric.closedBall c r) (y) (hy : y ∈ Metric.closedBall c r) :
      ‖T x - T y‖ ≤ 1 / 2 * ‖x - y‖ :=
    (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le
      (fun a ha ↦ (hball a ha).1) (fun a ha ↦ (hball a ha).2.2.1) hy hx
  obtain ⟨x,hx,huni,hb,hdist⟩ := chart_fixed_point T f c z r (H * ‖z - f c‖)
    (newton_center hi) hsmall hcon (fun q _ ↦ newton_fixed hs q)
  have hxz : f x = z := by
    have hm : x ∈ {q | q ∈ Metric.closedBall c r ∧ f q = z} := huni.symm ▸ mem_singleton x
    exact hm.2
  have hxr : ‖x - c‖ < r := (hb.trans_lt hdist).trans (half_lt_self hr)
  rw [← mul_assoc] at hb
  refine ⟨x,hxr,hxz,?_,(hball x hx).2.2.2,hb,?_⟩
  · intro q hq he
    have hm : q ∈ {q | q ∈ Metric.closedBall c r ∧ f q = z} :=
      ⟨Metric.mem_closedBall.mpr ((dist_eq_norm q c).trans_le hq.le),he⟩
    rw [huni] at hm
    exact hm
  · have hsub := Metric.closedBall_subset_closedBall hxr.le
        (α := Point n) (x := c)
    have hloc : ‖T x - T c‖ ≤ 4 * H ^ 2 * d⁻¹ * ‖x - c‖ * ‖x - c‖ := by
      apply (convex_closedBall c ‖x - c‖).norm_image_sub_le_of_norm_fderiv_le
        (fun a ha ↦ (hball a (hsub ha)).1) _ (Metric.mem_closedBall_self (norm_nonneg _))
        (Metric.mem_closedBall.mpr (dist_eq_norm x c).le)
      intro a ha
      have hbound := (hball a (hsub ha)).2.1
      rw [Metric.mem_closedBall, dist_eq_norm] at ha
      exact hbound.trans (mul_le_mul_of_nonneg_left ha (by positivity))
    have he : T x - T c = x - c - toEuclideanLin S⁻¹ (z - f c) := by
      rw [show T x = x from (newton_fixed hs x).mpr hxz]
      unfold T newton
      rw [← neg_sub z, map_neg, sub_neg_eq_add, sub_add_eq_sub_sub]
    rw [he, mul_assoc (4 * H ^ 2 * d⁻¹), ← sq] at hloc
    refine (hloc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2)
      (by positivity))).trans_eq ?_
    ring

#print axioms inverse_point
end DefinableGradient.NormalChart
