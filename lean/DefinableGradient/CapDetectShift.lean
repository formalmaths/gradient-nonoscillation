module

public import DefinableGradient.CapDetectProduct

/-! # The shift of a maximizing row -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Detection
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar WithLp InnerProductSpace
variable (D : HessianData) {y : Point (D.C.m + 1)} {s : ℝ} {j : Fin (D.C.m + 1)}
local notation "m₀" => D.C.m + 1
local notation "G₀" => D.L.gbar y
local notation "g₀" => toEuclideanLin (D.L.gbar y)
local notation "t₀" => D.L.a y
local notation "γ₀" => deriv (fun r ↦ D.F (y,r)) s
local notation "ζ₀" => D.φ j y s
local notation "w₀" => D.trial y s
local notation "e₀" => (EuclideanSpace.single (Fin.last D.C.m) (1 : ℝ) : Point m₀)
local notation "H₀" => toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)
local notation "u₀" => toEuclideanLin G₀⁻¹ (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1))
local notation "v₀" => (D.φ j y s)⁻¹ • (toEuclideanLin G₀⁻¹
  (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)))
local notation "d₀" => fderiv ℝ (fun x ↦ D.F (x,s)) y e₀
local notation "Hj" => Lift.row D.R j y
local notation "∇H" => dualRow D.L.gbar D.R j y
local notation "Γ₀" => Lift.correction D.L.gbar y
local notation "F₀" => (fun x ↦ D.F (x,s))
local notation "h₀" => hessian D.L.gbar (fun x ↦ D.F (x,s)) y
local notation "dg" => fderiv ℝ D.L.gbar y
local notation "W₁" => (fun x ↦ D.trial x s)
local notation "R₁" => (fun x ↦ Lift.row D.R j x (D.trial x s))
local notation "γ₁" => (fun x ↦ deriv (fun r ↦ D.F (x,r)) s)
local notation "φ₁" => (fun x ↦ D.φ j x s)
local notation "res₀" => Cap.residual (D.tensor y s) (D.mixed y s)
local notation "θ₀" => D.theta y s v₀
local notation "δ₀" => deriv (D.φ j y) s
local notation "δ₁" => deriv (fun r ↦ |D.φ j y r|) s

/-- Lemma 5.18 (nri:detect, eq:cap-row-shift). Substitute the covariant
product rule into the differentiated row and subtract the radial term. -/
theorem shift (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) (z : Point m₀) :
    ⟪u₀,toEuclideanLin (D.tensor y s) z⟫ - ζ₀ * ⟪D.mixed y s,z⟫ =
      t₀ * γ₀ * fderiv ℝ φ₁ y z - γ₀ * ζ₀ * fderiv ℝ D.L.a y z -
      t₀ * (t₀ * ∇H w₀ z + d₀ * Hj z) := by
  have ht := (Square.domain D.toComparisonData hy).2.2.1
  have h := base_product D (j := j) hy hs z
  rw [(row_derivative D hy hs).2] at h
  have he : γ₀ * ζ₀ = t₀ * Hj w₀ :=
    mul_div_cancel₀ _ (Downward.slope D.toComparisonData hy hs).1.ne'
  simp only [ComparisonData.tensor,ComparisonData.mixed,← ht,map_sub,map_smul,
    LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,inner_gradient_left,(raised D (j := j) hy).1]
  rw [he]
  linear_combination t₀ * h

/-- Lemma 5.18 (nri:detect, eq:cap-row-residual). Evaluate the residual
at z and multiply by the nonzero row ratio. -/
theorem residual_pair (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (hn : ζ₀ ≠ 0) (z : Point m₀) :
    ζ₀ * ⟪res₀ v₀,z⟫ =
      t₀ * γ₀ * fderiv ℝ φ₁ y z - γ₀ * ζ₀ * fderiv ℝ D.L.a y z -
      t₀ * (t₀ * ∇H w₀ z + d₀ * Hj z) := by
  have h : ⟪res₀ v₀,z⟫ = ⟪v₀,toEuclideanLin (D.tensor y s) z⟫ - ⟪D.mixed y s,z⟫ := by
    rw [real_inner_comm z (res₀ v₀),real_inner_comm _ v₀,real_inner_comm z (D.mixed y s)]
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,Cap.residual,
      sub_dotProduct,← dotProduct_mulVec]
    rfl
  rw [h,real_inner_smul_left,mul_sub,mul_inv_cancel_left₀ hn,shift D hy hs]

#print axioms shift
#print axioms residual_pair

end DefinableGradient.Bands.Detection
