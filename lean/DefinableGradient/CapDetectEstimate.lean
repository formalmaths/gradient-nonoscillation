module

public import DefinableGradient.CapDetectSign
public import DefinableGradient.CapDetectShift

/-! # The strict dual residual bound -/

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

/-- Lemma 5.18 (nri:detect, eq:cap-row-residual).
Apply the triangle inequality in a direction attaining the dual norm.
The three terms use regularity, the radial dual norm and stability. -/
theorem residual_estimate (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (he : |D.φ j y s| = D.ratio y s) (hr : D.ratio y s ∈ Icc D.b (2 * D.b))
    (hreg : D.reg y s j) :
    D.dualNorm y (res₀ v₀) ≤ D.τ * |θ₀| + (D.K + 1) * γ₀ := by
  have hγ := (Downward.slope D.toComparisonData hy hs).1
  have ht := (Square.domain D.toComparisonData hy).2.2.2
  have hn := (witness_size D hy he hr).1
  have hu := (theta_sign D hy hs he hr hreg).2.2.2.2.2
  obtain ⟨z,hz,hmax⟩ := dual_max D hy (res₀ v₀)
  have hp := dual_pair D hy (gradient φ₁ y) z hz
  have ha := dual_pair D hy (gradient D.L.a y) z hz
  rw [inner_gradient_left] at hp
  rw [(radial D hy s).2.1,inner_gradient_left] at ha
  have h₁ : |t₀ * γ₀ * fderiv ℝ φ₁ y z| ≤ γ₀ * (D.τ * |δ₀|) := by
    rw [abs_mul,abs_of_pos (mul_pos ht hγ),mul_comm t₀,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hp ht.le).trans hreg.2) hγ.le
  have h₂ : |γ₀ * ζ₀ * fderiv ℝ D.L.a y z| ≤ γ₀ * |ζ₀| := by
    rw [abs_mul,abs_mul,abs_of_pos hγ]
    exact mul_le_of_le_one_right (by positivity) ha
  have h₃ : |t₀ * (t₀ * ∇H w₀ z + d₀ * Hj z)| ≤ D.K * γ₀ * |ζ₀| := by
    rw [abs_mul,abs_of_pos ht]
    exact connection D hy hs he z hz
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hn)
  rw [← hmax,← abs_mul,residual_pair D hy hs hn]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add h₁ h₂)) h₃).trans ?_)
  exact le_of_eq (by linear_combination -D.τ * hu)

/-- Lemma 5.18 (nri:detect, eq:cap-row-residual).
Absorb the error using the lower label derivative bound and the
upper bound on the absolute row ratio. -/
theorem residual_strict (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    (he : |D.φ j y s| = D.ratio y s) (hr : D.ratio y s ∈ Icc D.b (2 * D.b))
    (hreg : D.reg y s j) :
    D.dualNorm y (res₀ v₀) < (8 * D.bound)⁻¹ * |θ₀| := by
  obtain ⟨_,_,_,_,hθ,h⟩ := theta_sign D hy hs he hr hreg
  have hγ := (Downward.slope D.toComparisonData hy hs).1
  have h₁ : γ₀ ≤ 2 * D.b / D.l * |θ₀| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ D.positive.2.1]
    exact (mul_le_mul_of_nonneg_left hreg.1 hγ.le).trans (h.symm.trans_le
      (mul_le_mul_of_nonneg_right (he.trans_le hr.2) hθ.le))
  refine (residual_estimate D hy hs he hr hreg).trans_lt ?_
  calc
    _ ≤ D.τ * |θ₀| + (D.K + 1) * (2 * D.b / D.l * |θ₀|) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by linarith [D.lower.2]))
    _ = (D.τ + 2 * D.b * (D.K + 1) / D.l) * |θ₀| := by ring
    _ < _ := mul_lt_mul_of_pos_right D.positive.2.2 hθ

#print axioms residual_estimate
#print axioms residual_strict

end DefinableGradient.Bands.Detection
