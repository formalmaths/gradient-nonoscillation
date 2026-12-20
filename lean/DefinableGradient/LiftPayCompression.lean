module

public import DefinableGradient.LiftGrowthJet
public import DefinableGradient.Recover
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Module

/-! # Differential compression of the sampled displacements -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands InnerProductSpace ContinuousLinearMap
variable {n : ℕ}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-compression). Product and chain rules for ζ. -/
theorem compact_deriv (z v : Point n) :
    fderiv ℝ compactify z v = (1 + ‖z‖^2) ^ (-(3/2) : ℝ) •
      ((1 + ‖z‖^2) • v - ⟪z,v⟫ • z) := by
  have hp : 0 < 1 + ‖z‖^2 := by positivity
  have hd := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add (1 : ℝ)
  have h := (hd.rpow_const (p := -(1 / 2)) (Or.inl hp.ne')).smul (hasFDerivAt_id z)
  have he : (compactify : Point n → Point n) =
      (fun x : Point n ↦ (1 + ‖x‖^2) ^ (-(1 / 2) : ℝ)) • id := by
    funext x
    change compactify x = (1 + ‖x‖^2) ^ (-(1 / 2) : ℝ) • x
    rw [compactify, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖^2),
      ← Real.sqrt_eq_rpow]
  rw [he, h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    coe_innerSL_apply, smul_eq_mul, two_smul, ContinuousLinearMap.id_apply, id_eq]
  rw [show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num,
    show (-(1 / 2) : ℝ) = 1 + -(3 / 2) by norm_num, Real.rpow_add hp, Real.rpow_one]
  module

/-- Lemma 4.11 (nri:pk:lift, eq:lift-compression). Both Cauchy–Schwarz inequalities. -/
theorem compression (z v : Point n) :
    ⟪v,fderiv ℝ compactify z v⟫ ≤ ‖v‖ * ‖fderiv ℝ compactify z v‖ ∧
    ⟪v,fderiv ℝ compactify z v⟫ =
      ((1 + ‖z‖^2) * ‖v‖^2 - ⟪z,v⟫^2) / (1 + ‖z‖^2) ^ (3/2 : ℝ) ∧
    (1 + ‖z‖^2) ^ (-(3/2) : ℝ) * ‖v‖^2 ≤ ⟪v,fderiv ℝ compactify z v⟫ := by
  refine ⟨(le_abs_self _).trans (abs_real_inner_le_norm _ _), ?_⟩
  rw [compact_deriv, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_comm z v]
  constructor
  · rw [Real.rpow_neg (by positivity), div_eq_inv_mul, sq ⟪z,v⟫]
    ring
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (abs_real_inner_le_norm z v)
    rw [sq_abs, mul_pow] at h
    nlinarith

/-- Lemma 4.11 (nri:pk:lift, eq:lift-controlled). Cancel the test vector in compression. -/
theorem compressed (z v : Point n) :
    ‖v‖ / (1 + ‖z‖^2)^2 ≤ ‖fderiv ℝ compactify z v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have h := compression z v
  have hp : 0 < 1 + ‖z‖^2 := by positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  refine le_trans ?_ (h.2.2.trans h.1)
  rw [Real.rpow_neg hp.le, ← mul_div_assoc, ← sq, ← div_eq_inv_mul]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  exact_mod_cast (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖z‖] :
    1 ≤ 1 + ‖z‖^2) (by norm_num : (3 / 2 : ℝ) ≤ (2 : ℕ)))

#print axioms compact_deriv
#print axioms compression
#print axioms compressed

end DefinableGradient.Lift.Sample
