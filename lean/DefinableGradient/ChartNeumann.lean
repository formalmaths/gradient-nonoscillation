module

public import DefinableGradient.ChartInverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Neumann inversion of the chart derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

/-- Lemma 2.45 (nri:s2:inverse), the Neumann series for I − B D with
B the inverse of the reference derivative. The geometric series gives
a two-sided inverse for B D, hence also for D. -/
theorem chart_neumann {n : ℕ} (S : Mat n) (D : Point n →L[ℝ] Point n) (hs : S.det ≠ 0)
    (hsmall : ‖(toEuclideanLin S⁻¹).toContinuousLinearMap‖ *
      ‖D - (toEuclideanLin S).toContinuousLinearMap‖ < 1) : IsUnit D := by
  let A := (toEuclideanLin S).toContinuousLinearMap
  let B := (toEuclideanLin S⁻¹).toContinuousLinearMap
  have hAB : A * B = 1 := by
    ext1 x
    change toEuclideanLin S (toEuclideanLin S⁻¹ x) = x
    rw [← Rotation.act_mul,mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hs),Rotation.act_one]
  have hBA : B * A = 1 := by
    ext1 x
    change toEuclideanLin S⁻¹ (toEuclideanLin S x) = x
    rw [← Rotation.act_mul,nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hs),Rotation.act_one]
  have h : ‖1 - B * D‖ < 1 := by
    rw [← hBA, ← mul_sub]
    refine (norm_mul_le B (A - D)).trans_lt ?_
    rwa [norm_sub_rev]
  have hunit := IsUnit.one_sub_of_norm_lt_one h
  rw [sub_sub_cancel] at hunit
  have ha : IsUnit A := isUnit_iff_exists.mpr ⟨B,hAB,hBA⟩
  simpa only [← mul_assoc,hAB,one_mul] using ha.mul hunit

variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}

/-- Lemma 2.45 (nri:s2:inverse), the derivative is invertible throughout
the closed chart ball by the variation bound and 4H²a = 1/2. -/
theorem ChartBounds.neumann_on_ball (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖) (hU : U = {u | 0 < δ u})
    (u : Point m) (hu : u ∈ U) (q : Point (m + k.val))
    (hq : ‖q - concatenate u (0 : Point k)‖ ≤ (8 * H ^ 2)⁻¹ * δ u) :
    IsUnit (fderiv ℝ (Φ ∘ unpack m k.val) q) := by
  apply chart_neumann (S u) _ (hb.nonsingular u hu)
  have pos : 0 < H := zero_lt_one.trans_le hb.bound
  have hd : 0 < δ u := hU.subset hu
  have hi : ‖(S u)⁻¹‖ ≤ H :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (hb.estimate u hu))
  rw [l2_opNorm_def] at hi
  have hg := hb.variation hδ hU u hu q hq
  apply lt_of_le_of_lt (mul_le_mul hi hg (norm_nonneg _) pos.le)
  calc
    _ ≤ H * (4 * H * (δ u)⁻¹ * ((8 * H ^ 2)⁻¹ * δ u)) := by
      gcongr
    _ = 1 / 2 := by field_simp; ring
    _ < 1 := by norm_num

#print axioms chart_neumann
#print axioms ChartBounds.neumann_on_ball

end DefinableGradient.NormalChart
