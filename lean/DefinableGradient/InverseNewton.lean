module

public import DefinableGradient.InverseCoordinates
public import DefinableGradient.Rotation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The Newton map on the closed chart ball -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

open Matrix
variable {n : ℕ} {H d : ℝ} {S : Mat n} {f : Point n → Point n} {c z : Point n}

/-- Lemma 2.45 (nri:s2:inverse), eq:chart:contract. -/
def newton (S : Mat n) (f : Point n → Point n) (z q : Point n) :=
  q - toEuclideanLin S⁻¹ (f q - z)

theorem newton_fixed (hs : S.det ≠ 0) (q : Point n) :
    newton S f z q = q ↔ f q = z := by
  rw [newton, sub_eq_self]
  constructor
  · intro he
    have h := congrArg (toEuclideanLin S) he
    rw [← Rotation.act_mul, mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hs),
      Rotation.act_one, map_zero] at h
    exact sub_eq_zero.mp h
  · intro he
    rw [he, sub_self, map_zero]

theorem newton_center (hi : ‖S⁻¹‖ ≤ H) :
    ‖newton S f z c - c‖ ≤ H * ‖z - f c‖ := by
  rw [newton, sub_right_comm, sub_self, zero_sub, norm_neg, norm_sub_rev z]
  rw [l2_opNorm_def] at hi
  exact ((toEuclideanLin S⁻¹).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

theorem newton_bound (hs : S.det ≠ 0) (hi : ‖S⁻¹‖ ≤ H) (q : Point n)
    (hf : DifferentiableAt ℝ f q)
    (hv : ‖fderiv ℝ f q - (toEuclideanLin S).toContinuousLinearMap‖ ≤
       4 * H * d⁻¹ * ‖q - c‖) :
    DifferentiableAt ℝ (newton S f z) q ∧
    ‖fderiv ℝ (newton S f z) q‖ ≤ 4 * H^2 * d⁻¹ * ‖q - c‖ ∧
    (‖fderiv ℝ (newton S f z) q‖ ≤ 1 / 2 → Function.Injective (fderiv ℝ f q)) := by
  let B := (toEuclideanLin S⁻¹).toContinuousLinearMap
  let A := (toEuclideanLin S).toContinuousLinearMap
  have hd : HasFDerivAt (newton S f z)
      (ContinuousLinearMap.id ℝ _ - B.comp (fderiv ℝ f q)) q :=
    (hasFDerivAt_id q).sub (B.hasFDerivAt.comp q (hf.hasFDerivAt.sub_const z))
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · have he : fderiv ℝ (newton S f z) q = B.comp (A - fderiv ℝ f q) := by
      rw [hd.fderiv]
      ext1 v
      change v - B _ = B (A v - _)
      rw [map_sub]
      have hh : B (A v) = v := by
        change toEuclideanLin S⁻¹ (toEuclideanLin S v) = v
        rw [← Rotation.act_mul, nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hs), Rotation.act_one]
      rw [hh]
    rw [he]
    have hb : ‖B‖ ≤ H := by rw [l2_opNorm_def] at hi; exact hi
    rw [norm_sub_rev] at hv
    calc
      _ ≤ ‖B‖ * ‖A - fderiv ℝ f q‖ := B.opNorm_comp_le _
      _ ≤ H * (4 * H * d⁻¹ * ‖q - c‖) :=
        mul_le_mul hb hv (norm_nonneg _) ((norm_nonneg _).trans hb)
      _ = _ := by ring
  · intro he v w h
    have hl := (fderiv ℝ (newton S f z) q).le_opNorm (v - w)
    have ht := hl.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    rw [hd.fderiv] at ht
    change ‖v - w - B (fderiv ℝ f q (v - w))‖ ≤ _ at ht
    rw [map_sub, h, sub_self, map_zero, sub_zero] at ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

#print axioms newton_fixed
#print axioms newton_center
#print axioms newton_bound
end DefinableGradient.NormalChart
