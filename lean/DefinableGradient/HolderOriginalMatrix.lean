module

public import DefinableGradient.HolderOriginalScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), analytic regularity of the shear matrix -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

/-- Proposition 9.4(i) (nri:holderexample).
Assemble the nine scalar analytic coefficients in the operator norm
topology using the continuous linear equivalence of finite dimensions. -/
theorem shear_matrix_analytic {f : Point 3 → Mat 3} {x : Point 3}
    (h : ∀ i j, AnalyticAt ℝ (fun y ↦ f y i j) x) : AnalyticAt ℝ f x := by
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat 3 :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have h' : AnalyticAt ℝ (fun y i j ↦ f y i j) x :=
    analyticAt_pi_iff.mpr fun i ↦ analyticAt_pi_iff.mpr (h i)
  exact (L.analyticAt _).comp h'

#print axioms shear_matrix_analytic

/-- Proposition 9.4(i) (nri:holderexample).
The entries of B are polynomial in the two shear coordinates. -/
theorem analytic_shear {v : Point 3 → Point 2} {x : Point 3}
    (h : ∀ i, AnalyticAt ℝ (fun y ↦ v y i) x) :
    AnalyticAt ℝ (B ∘ v) x := by
  apply shear_matrix_analytic
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Function.comp_apply,B,sq2]
  · exact analyticAt_const.add (((h 0).pow 2).add ((h 1).pow 2))
  · exact (h 0).neg
  · exact (h 1).neg
  · exact (h 0).neg
  · exact analyticAt_const
  · exact analyticAt_const
  · exact (h 1).neg
  · exact analyticAt_const
  · exact analyticAt_const

#print axioms analytic_shear

end DefinableGradient.Examples
