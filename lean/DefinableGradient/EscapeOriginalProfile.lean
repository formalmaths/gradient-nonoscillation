module

public import DefinableGradient.HolderOriginalScale
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # The transverse profile for the escaping orbit -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

/-- Proposition 9.6 (prop:metric). The constant K. -/
def K (k l : ℕ) : ℝ := 4 ^ l * (k+1 : ℝ) * (2*l+1 : ℝ)

/-- Proposition 9.6 (prop:metric). The transverse profile h. -/
def profile (l : ℕ) (A : Mat 2) (z : Point 2) : Point 2 :=
  ((2 : ℝ) ^ l * ((1 + ‖z‖ ^ 2)⁻¹) ^ l) • act A z

/-- Proposition 9.6 (prop:metric). The auxiliary function u. -/
def weight (z : Point 2) : ℝ := 1 + ‖z‖

#print axioms K
#print axioms profile
#print axioms weight

variable {k l : ℕ} {A : Mat 2}

/-- Proposition 9.6 (prop:metric), eq:escape-dh. The product and
chain rules for the scalar power and the linear factor. The identity
is evaluated on an arbitrary vector. -/
theorem profile_deriv (hl : 0 < l) (A : Mat 2) (z : Point 2) :
    DifferentiableAt ℝ (profile l A) z ∧
    ∀ b : Point 2, fderiv ℝ (profile l A) z b = ((2 : ℝ) ^ l * ((1 + ‖z‖ ^ 2)⁻¹) ^ l) •
      act A (b - (2*l*(1+‖z‖ ^ 2)⁻¹ * ⟪z,b⟫) • z) := by
  have hd := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add (1 : ℝ)
  have hp : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt z hd
  have hpow := (hasDerivAt_pow l (1 + ‖z‖ ^ 2)⁻¹).comp_hasFDerivAt z hi
  have h := (hpow.const_mul ((2 : ℝ) ^ l)).smul (act A).hasFDerivAt
  refine ⟨h.differentiableAt,fun b ↦ ?_⟩
  refine (congrArg (fun L : Point 2 →L[ℝ] Point 2 ↦ L b) h.fderiv).trans ?_
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    coe_innerSL_apply, smul_eq_mul, map_sub, map_smul, ← inv_pow, two_smul]
  rw [show ((1+‖z‖ ^ 2)⁻¹) ^ l = ((1+‖z‖ ^ 2)⁻¹) ^ (l-1)*(1+‖z‖ ^ 2)⁻¹ by
    rw [← pow_succ,Nat.sub_add_cancel hl]]
  module

#print axioms profile_deriv

/-- Proposition 9.6 (prop:metric), eq:escape-h. Bound the norm of
J − kI by the triangle inequality and the orthogonality of J. -/
theorem op_bound (ha : A = J - (k : ℝ) • (1 : Mat 2)) : ‖act A‖ ≤ (k : ℝ) + 1 := by
  rw [ha,map_sub,map_smul]
  apply le_trans (norm_sub_le _ _)
  have hj : ‖act J‖ = 1 := rotation_orthogonal.2
  have h1 : act 1 = ContinuousLinearMap.id ℝ (Point 2) := by
    apply ContinuousLinearMap.ext
    intro u
    simp
  rw [hj,h1,norm_smul,ContinuousLinearMap.norm_id,Real.norm_of_nonneg (by positivity),
    mul_one,add_comm]

#print axioms op_bound

end DefinableGradient.Examples.Escape
