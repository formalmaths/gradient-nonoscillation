module

public import DefinableGradient.HolderOriginalScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), convergence of the orbit -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

/-- Proposition 9.4(viii) (nri:holderexample).
Combine the two component limits with the Euclidean triangle inequality. -/
theorem triple_tendsto_zero {a : ℝ → ℝ} {c : ℝ → Point 2} {θ : ℝ → Point 3}
    (he : ∀ᶠ t in atTop, θ t = triple (a t) (c t)) (ha : Tendsto a atTop (𝓝 0))
    (hc : Tendsto (fun t ↦ ‖c t‖) atTop (𝓝 0)) : Tendsto θ atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h : Tendsto (fun t ↦ |a t| + ‖c t‖) atTop (𝓝 0) := by
    simpa using ha.abs.add hc
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ h
  filter_upwards [he] with t ht
  rw [ht,← sq_le_sq₀ (norm_nonneg _) (by positivity),triple_norm_sq,add_sq,sq_abs]
  linarith [mul_nonneg (abs_nonneg (a t)) (norm_nonneg (c t))]

#print axioms triple_tendsto_zero

end DefinableGradient.Examples
