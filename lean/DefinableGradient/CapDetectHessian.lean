module

public import DefinableGradient.CapDetectBasis

/-! # Contraction of the covariant Hessian -/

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

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation).
The metric pairing with W is the differential of the base slice. -/
theorem trial_pair (hy : y ∈ D.O) (c : Point m₀) :
    ⟪w₀,g₀ c⟫ = fderiv ℝ F₀ y c := by
  have ht := ((Comparison.metric_bounds D.C D.L).1 y (D.base.2.2 hy).1).1
  have h := DiskMetric.pair_transpose G₀ w₀ c
  rw [← ht] at h
  rw [h,ComparisonData.trial,raise_id D hy,inner_gradient_left]

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation).
Contract the coordinate Hessian on arbitrary vectors. The Koszul
expansion makes bilinearity of the correction explicit. -/
theorem contraction (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) (u z : Point m₀) :
    ⟪u,toEuclideanLin h₀ z⟫ =
      fderiv ℝ (fderiv ℝ F₀) y u z - fderiv ℝ F₀ y (Γ₀ u z) := by
  let T := fun a b : Point m₀ ↦
    2 * (fderiv ℝ (fderiv ℝ F₀) y a b - ⟪a,toEuclideanLin h₀ b⟫) -
      (⟪w₀,toEuclideanLin (dg a) b⟫ + ⟪w₀,toEuclideanLin (dg b) a⟫ -
       ⟪a,toEuclideanLin (dg w₀) b⟫)
  have hh (a b) : T a b = 2 * (fderiv ℝ (fderiv ℝ F₀) y a b - ⟪a,toEuclideanLin h₀ b⟫) -
      2 * fderiv ℝ F₀ y (Γ₀ a b) := by
    unfold T
    rw [← koszul D hy a b w₀,trial_pair D hy]
  suffices h : T u z = 0 by
    rw [hh] at h
    linarith only [h]
  apply basis_zero (fun a ↦ T a z)
  · intro a b
    have h (p q : Point m₀ →L[ℝ] ℝ) : (p + q) z = p z + q z := rfl
    simp only [T,map_add,h,LinearMap.add_apply,inner_add_left,
      inner_add_right]
    ring
  · intro r a
    have h (p : Point m₀ →L[ℝ] ℝ) : (r • p) z = r * p z := rfl
    simp only [T,map_smul,h,LinearMap.smul_apply,real_inner_smul_left,
      real_inner_smul_right]
    ring
  intro i
  apply basis_zero (T (EuclideanSpace.single i 1))
  · intro a b
    simp only [T,map_add,LinearMap.add_apply,inner_add_right]
    ring
  · intro r a
    simp only [T,map_smul,LinearMap.smul_apply,real_inner_smul_right,smul_eq_mul]
    ring
  intro k
  rw [hh,entry D hy hs i k]
  ring

#print axioms trial_pair
#print axioms contraction

end DefinableGradient.Bands.Detection
