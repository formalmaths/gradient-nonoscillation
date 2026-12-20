module

public import DefinableGradient.EscapeOriginalTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Sharp lower bound on the longitudinal axis -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

variable {k l : ℕ} {A : Mat 2} {s : ℝ → ℝ} {d : Point 3 → ℝ} {v : Point 3 → Point 2}
    {M : Point 3 → Mat 3}

/-- Proposition 9.6 (prop:metric), eq:escape-axis. The exact norm
of the skew part minus the scalar matrix. -/
theorem exact_norm (ha : A = J - (k : ℝ) • (1 : Mat 2)) :
    Aᵀ * A = (1 + (k : ℝ) ^ 2) • (1 : Mat 2) ∧
    ‖act A‖ = Real.sqrt (1 + (k : ℝ) ^ 2) := by
  have ht : Aᵀ * A = (1 + (k : ℝ) ^ 2) • (1 : Mat 2) := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two,transpose_apply,transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [ha,J] <;> ring
  refine ⟨ht,?_⟩
  rw [← Matrix.cstar_norm_def,← Real.sqrt_sq (norm_nonneg A),CStarRing.norm_sq,
    Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,ht,
    norm_smul,norm_one,Real.norm_of_nonneg (by positivity),mul_one]

#print axioms exact_norm

/-- Proposition 9.6 (prop:metric), eq:escape-axis. The rescaled
profile has derivative 2 ^ ℓ A at zero. Restrict to the planar block
and compare with DM using the lower transfer estimate. -/
theorem axis (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (hk : 0 < k) (hl : 0 < l)
    (ha : A = J - (k : ℝ) • (1 : Mat 2)) (hv : ∀ x y, d (triple x y) =
    (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k * ‖y‖ ^ 2) ^ l ∧
    v (triple x y) = ((2 : ℝ) ^ l * x * (d (triple x y))⁻¹) • act A y)
    (hd : Differentiable ℝ v) (ht : ∀ w, ‖fderiv ℝ v w‖ ≤ ‖fderiv ℝ M w‖)
    (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
    let Y := fderiv ℝ (fun y ↦ v (triple x y)) 0
    x * ‖Y‖ ≤ x * ‖fderiv ℝ M (triple x 0)‖ ∧
    x * ‖Y‖ = 2 ^ l * x ^ 2 * (1 + x ^ 2)⁻¹ * Real.sqrt (1 + (k : ℝ) ^ 2) ∧
    1 ≤ x * ‖Y‖ := by
  intro Y
  have hx' : 1 < x := hx
  have hp := zero_lt_one.trans hx'
  have hD : fderiv ℝ (profile l A) 0 = ((2 : ℝ) ^ l) • act A := by
    apply ContinuousLinearMap.ext
    intro b
    rw [(profile_deriv hl A 0).2]
    change _ = ((2 : ℝ) ^ l) • act A b
    simp
  have heq : x * ‖Y‖ = 2 ^ l * x ^ 2 * (1+x ^ 2)⁻¹ * Real.sqrt (1+(k : ℝ) ^ 2) := by
    unfold Y
    rw [(dy hs hl hv x 0).fderiv,smul_zero,hD,norm_smul,norm_smul,(exact_norm ha).2,
      (root_scale hs x).1,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    ring
  refine ⟨?_,heq,?_⟩
  · unfold Y
    rw [(dy hs hl hv x 0).fderiv]
    exact mul_le_mul_of_nonneg_left ((split_norm (hd _) (dx hs hk hl hv x 0)
      (dy hs hl hv x 0)).1.trans (ht _)) hp.le
  rw [heq]
  have hs' : 1 ≤ Real.sqrt (1 + (k : ℝ) ^ 2) := by
    exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  apply one_le_mul_of_one_le_of_one_le _ hs'
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  have hpow : (2 : ℝ) ≤ 2 ^ l := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ l from hl)
  exact (show 1 + x ^ 2 ≤ 2*x ^ 2 by nlinarith).trans
    (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))

#print axioms axis

end DefinableGradient.Examples.Escape
