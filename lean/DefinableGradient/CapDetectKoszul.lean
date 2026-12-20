module

public import DefinableGradient.CapDetectStable

/-! # Koszul formula for the entire polar base -/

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

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation). Apply
the Koszul formula in the full polar coordinates. This is the
coordinate calculation of 4.12 with the full metric. -/
theorem koszul (hy : y ∈ D.O) (w c ξ : Point m₀) :
    let d := dg
    2 * ⟪ξ,g₀ (Γ₀ w c)⟫ =
      ⟪ξ,toEuclideanLin (d w) c⟫ + ⟪ξ,toEuclideanLin (d c) w⟫ -
        ⟪w,toEuclideanLin (d ξ) c⟫ := by
  intro d
  let q := (innerSL ℝ w).comp ((chartAction.comp d).flip c)
  let u := (toDual ℝ _).symm q
  have h : Γ₀ w c = toEuclideanLin G₀⁻¹
      ((2 : ℝ)⁻¹ • (toEuclideanLin (d w) c + toEuclideanLin (d c) w - u)) := by
    unfold Lift.correction
    dsimp only
    congr 1
    ext i
    have he : u i = ⟪w,toEuclideanLin (d (EuclideanSpace.single i 1)) c⟫ := by
      unfold u
      rw [Rows.coordinates,EuclideanSpace.basisFun_apply]
      rfl
    change (toEuclideanLin (d w) c i + toEuclideanLin (d c) w i -
      ⟪w,toEuclideanLin (d (EuclideanSpace.single i 1)) c⟫) / 2 =
      (2 : ℝ)⁻¹ * (toEuclideanLin (d w) c i + toEuclideanLin (d c) w i - u i)
    rw [he]
    ring
  have hu : ⟪ξ,u⟫ = ⟪w,toEuclideanLin (d ξ) c⟫ := by
    unfold u
    rw [real_inner_comm,toDual_symm_apply]
    rfl
  rw [h,raise_id D hy,real_inner_smul_right,inner_sub_right,inner_add_right,hu]
  ring

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation).
Differentiating metric symmetry in a constant direction. -/
theorem derivative_symm (hy : y ∈ D.O) (w c ξ : Point m₀) :
    ⟪w,toEuclideanLin (dg ξ) c⟫ = ⟪c,toEuclideanLin (dg ξ) w⟫ := by
  have ho := D.base.2.1.mem_nhds hy
  have hd := (((Comparison.metric_smooth D.C D.L).mono
    (show D.O ⊆ D.C.polarDomain from fun _ h ↦ (D.base.2.2 h).1)).contDiffAt ho).differentiableAt
    (by norm_num)
  have hc (u z : Point m₀) := (innerSL ℝ u).hasFDerivAt.comp y
    (Freezing.evaluation (chartAction.hasFDerivAt.comp y hd.hasFDerivAt) z)
  have hh := (hc w c).unique ((hc c w).congr_of_eventuallyEq (by
    filter_upwards [ho] with x hx
    have ht := ((Comparison.metric_bounds D.C D.L).1 x (D.base.2.2 hx).1).1
    have h := DiskMetric.pair_transpose (D.L.gbar x) w c
    rw [← ht,real_inner_comm c _] at h
    exact h))
  exact DFunLike.congr_fun hh ξ

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation).
Sum two Koszul identities to distribute the metric derivative. -/
theorem compatibility (hy : y ∈ D.O) (z w u : Point m₀) :
    ⟪u,toEuclideanLin (dg z) w⟫ =
      ⟪u,g₀ (Γ₀ z w)⟫ + ⟪w,g₀ (Γ₀ u z)⟫ := by
  have h₁ := koszul D hy z w u
  have h₂ := koszul D hy u z w
  dsimp only at h₁ h₂
  rw [derivative_symm D hy w u,derivative_symm D hy w z] at h₂
  linarith only [h₁,h₂]

#print axioms koszul
#print axioms derivative_symm
#print axioms compatibility

end DefinableGradient.Bands.Detection
