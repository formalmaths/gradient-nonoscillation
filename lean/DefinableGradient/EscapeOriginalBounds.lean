module

public import DefinableGradient.EscapeOriginalProfile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Quantitative decay of the transverse profile and its derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

variable {k l : ℕ} {A : Mat 2}

/-- Proposition 9.6 (prop:metric), eq:escape-h. The estimate
u² ≤ 2(1+|z|²) in the scalar power factor, with the weight retained. -/
theorem scalar_profile (z : Point 2) (l : ℕ) :
    ((2 : ℝ) ^ l * ((1 + ‖z‖ ^ 2)⁻¹) ^ l) * weight z ^ (2*l) ≤ (4 : ℝ) ^ l := by
  rw [pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by unfold weight; positivity)
  rw [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  unfold weight
  nlinarith [sq_nonneg (‖z‖ - 1)]

#print axioms scalar_profile

/-- Proposition 9.6 (prop:metric), eq:escape-h. Bound the norm of
the rank-one correction in Dh by ‖zzᵀ‖ = ‖z‖². -/
theorem radial_bound (z b : Point 2) (l : ℕ) :
    ‖b - (2*l*(1+‖z‖ ^ 2)⁻¹ * ⟪z,b⟫) • z‖ ≤ (2*l+1 : ℝ) * ‖b‖ := by
  apply (norm_sub_le _ _).trans
  rw [add_mul,one_mul,add_comm _ ‖b‖]
  apply add_le_add_right
  have h := (InnerProductSpace.rankOne ℝ z z).le_opNorm b
  rw [InnerProductSpace.norm_rankOne,← sq] at h
  change ‖⟪z,b⟫ • z‖ ≤ ‖z‖ ^ 2 * ‖b‖ at h
  rw [mul_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  calc
    _ = (2*l*‖b‖ : ℝ) * (‖z‖ ^ 2 / (1+‖z‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left zero_le_one))

#print axioms radial_bound

/-- Proposition 9.6 (prop:metric), eq:escape-h. Apply the matrix
norm bound and the two preceding estimates to h and Dh. -/
theorem profile_bounds (hl : 0 < l) (ha : A = J - (k : ℝ) • (1 : Mat 2)) (z : Point 2) :
    ‖profile l A z‖ ≤ K k l * (weight z ^ (2*l-1))⁻¹ ∧
    ‖fderiv ℝ (profile l A) z‖ ≤ K k l * (weight z ^ (2*l))⁻¹ := by
  let u := weight z
  let c := (2 : ℝ) ^ l * ((1 + ‖z‖ ^ 2)⁻¹) ^ l
  have hu : 0 < u := by unfold u weight; positivity
  have hc : 0 < c := by unfold c; positivity
  have hA (b) := ((act A).le_opNorm b).trans
    (mul_le_mul_of_nonneg_right (op_bound ha) (norm_nonneg _))
  have hz : ‖z‖ ≤ u := le_add_of_nonneg_left zero_le_one
  have hpow : c * u ^ (2*l) ≤ 4 ^ l := scalar_profile z l
  constructor
  · rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos hu _),profile,norm_smul,
      Real.norm_of_nonneg hc.le]
    calc
      _ ≤ c * (((k : ℝ)+1)*u) * u ^ (2*l-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((hA z).trans (mul_le_mul_of_nonneg_left hz (by positivity))) hc.le) (by positivity)
      _ = c * u ^ (2*l) * ((k : ℝ)+1) := by
        rw [show 2*l = 2*l-1+1 by omega,pow_succ,Nat.add_sub_cancel]
        ring
      _ ≤ 4 ^ l * ((k : ℝ)+1) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold K weight; positivity)
  intro b
  rw [(profile_deriv hl A z).2,norm_smul,Real.norm_of_nonneg hc.le]
  refine (mul_le_mul_of_nonneg_left ((hA _).trans
    (mul_le_mul_of_nonneg_left (radial_bound z b l) (by positivity))) hc.le).trans ?_
  have hpow' : c ≤ 4 ^ l * (u ^ (2*l))⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact hpow
  exact (mul_le_mul_of_nonneg_right hpow' (by positivity : 0 ≤
    ((k : ℝ)+1) * ((2*l+1 : ℝ) * ‖b‖))).trans_eq (by unfold u K; ring)

#print axioms profile_bounds

end DefinableGradient.Examples.Escape
