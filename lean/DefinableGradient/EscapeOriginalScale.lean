module

public import DefinableGradient.EscapeOriginalBounds
public import DefinableGradient.HolderOriginalCircle
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # The longitudinal scale and the product radius -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

variable {k l : ℕ} {A : Mat 2} {s : ℝ → ℝ} {d : Point 3 → ℝ} {v : Point 3 → Point 2}
    {M : Point 3 → Mat 3}

/-- Proposition 9.6 (prop:metric), eq:escape-scale. Basic identities,
bounds and the derivative of the longitudinal scale. -/
theorem root_scale (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (x : ℝ) :
    s x ^ 2 = 1 + x ^ 2 ∧ 1 ≤ s x ∧ |x| ≤ s x ∧
      HasDerivAt s (x * (s x)⁻¹) x := by
  have hn : 0 ≤ s x := by rw [hs]; positivity
  have hp : 0 < 1 + x ^ 2 := by positivity
  have he : s x ^ 2 = 1 + x ^ 2 := by rw [hs,Real.sq_sqrt hp.le]
  refine ⟨he,?_,?_,?_⟩
  · rw [← sq_le_sq₀ zero_le_one hn,he,one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [← sq_le_sq₀ (abs_nonneg _) hn,he,sq_abs]
    exact le_add_of_nonneg_left zero_le_one
  have h := ((hasDerivAt_pow 2 x).const_add (1 : ℝ)).sqrt hp.ne'
  have hs' : s = fun u ↦ Real.sqrt (1 + u ^ 2) := funext hs
  rw [hs']
  convert h using 1
  norm_num
  field_simp

#print axioms root_scale

/-- Proposition 9.6 (prop:metric), eq:escape-scale. The rescaled
transverse coordinate Z = sᵏy absorbs the longitudinal power. The
product radius dominates one and the ambient norm. -/
theorem scale (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (hv : ∀ x y, d (triple x y) =
    (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k * ‖y‖ ^ 2) ^ l ∧
    v (triple x y) = ((2 : ℝ) ^ l * x * (d (triple x y))⁻¹) • act A y)
    (x : ℝ) (y : Point 2) :
    let z := s x ^ k • y
    v (triple x y) = (x * (s x ^ (k+2))⁻¹) • profile l A z ∧
    max 1 ‖triple x y‖ ≤ s x * weight z := by
  intro z
  obtain ⟨he,h1,hx,_⟩ := root_scale hs x
  have hr := zero_lt_one.trans_le h1
  have hz : ‖z‖ = s x ^ k * ‖y‖ := by
    rw [show z = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hz2 : ‖z‖ ^ 2 = (1+x^2)^k * ‖y‖^2 := by
    rw [hz,mul_pow,← pow_mul,mul_comm k, pow_mul,he]
  constructor
  · rw [(hv x y).2,(hv x y).1,profile,hz2,show z = _ from rfl,map_smul,
      smul_smul,smul_smul,← he,pow_add, inv_pow]
    congr 1
    field_simp
  have hy : ‖y‖ ≤ ‖z‖ := by
    rw [hz]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1)
  have hu : 1 ≤ weight z := le_add_of_nonneg_right (norm_nonneg _)
  refine max_le (one_le_mul_of_one_le_of_one_le h1 hu) ?_
  calc
    _ ≤ |x| + ‖y‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),triple_norm_sq,add_sq,sq_abs]
      linarith [show 0 ≤ 2 * |x| * ‖y‖ by positivity]
    _ ≤ s x + s x * ‖z‖ := add_le_add hx
      (hy.trans (le_mul_of_one_le_left (norm_nonneg _) h1))
    _ = _ := by rw [weight,mul_add,mul_one]

#print axioms scale

end DefinableGradient.Examples.Escape
